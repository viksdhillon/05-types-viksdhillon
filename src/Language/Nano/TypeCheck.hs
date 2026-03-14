{-# LANGUAGE FlexibleInstances, OverloadedStrings, BangPatterns #-}
{-# LANGUAGE InstanceSigs #-}

{- HLINT ignore -}

module Language.Nano.TypeCheck where

import Language.Nano.Types
import Language.Nano.Parser

import qualified Data.List as L
import           Text.Printf (printf)  
import           Control.Exception (throw)

--------------------------------------------------------------------------------
typeOfFile :: FilePath -> IO Type
typeOfFile f = parseFile f >>= typeOfExpr

typeOfString :: String -> IO Type
typeOfString s = typeOfExpr (parseString s)

typeOfExpr :: Expr -> IO Type
typeOfExpr e = do
  let (!st, t) = infer initInferState preludeTypes e
  if (length (stSub st)) < 0 then throw (Error ("count Negative: " ++ show (stCnt st)))
  else return t

--------------------------------------------------------------------------------
-- Problem 1: Warm-up
--------------------------------------------------------------------------------

-- | Things that have free type variables
class HasTVars a where
  freeTVars :: a -> [TId]

-- | Type variables of a type
instance HasTVars Type where
  freeTVars :: Type -> [TId]
  freeTVars TInt     = []
  freeTVars TBool    = []  
  freeTVars (TVar x) = L.nub [x]
  freeTVars (TList t1) = L.nub (freeTVars t1)
  freeTVars (t1 :=> t2) = L.nub (freeTVars t1 ++ freeTVars t2)
  

-- | Free type variables of a poly-type (remove forall-bound vars)
instance HasTVars Poly where
  freeTVars :: Poly -> [TId]
  freeTVars (Mono t1) = L.nub (freeTVars t1)
  freeTVars (Forall tid p1) = L.nub (freeTVars p1 L.\\ [tid])

-- | Free type variables of a type environment
instance HasTVars TypeEnv where
  freeTVars :: TypeEnv -> [TId]
  freeTVars gamma   = concat [freeTVars s | (x, s) <- gamma]  
  
-- | Look up a variable in a type environment
lookupVarType :: Id -> TypeEnv -> Poly
lookupVarType x ((y, s) : gamma)
  | x == y    = s
  | otherwise = lookupVarType x gamma
lookupVarType x [] = throw (Error ("unbound variable: " ++ x))

-- | Extend a type environment with a new binding
extendTypeEnv :: Id -> Poly -> TypeEnv -> TypeEnv
extendTypeEnv x s gamma = (x,s) : gamma  

-- | Look up a type variable in a substitution;
--   if not present, return the variable unchanged
lookupTVar :: TId -> Subst -> Type
lookupTVar a [] = TVar a
lookupTVar a ((x,y):xs) = if (x == a) then y else lookupTVar a xs

-- | Remove a type variable from a substitution
removeTVar :: TId -> Subst -> Subst
removeTVar a [] = []
removeTVar a sub = filter (\(x,t) -> x /= a) sub
     
-- | Things to which type substitutions can be applied
class Substitutable a where
  apply :: Subst -> a -> a
  
-- | Apply substitution to type
instance Substitutable Type where  
  apply :: Subst -> Type -> Type
  apply sub TInt = TInt
  apply sub TBool = TBool
  apply sub (TVar a) = lookupTVar a sub
  apply sub (TList t) = TList (apply sub t)
  apply sub (t1 :=> t2) = apply sub t1 :=> apply sub t2

-- | Apply substitution to poly-type
instance Substitutable Poly where    
  apply :: Subst -> Poly -> Poly
  apply sub (Mono t) = Mono (apply sub t)
  apply sub (Forall a p) = Forall a (apply (removeTVar a sub) p)
-- | Apply substitution to (all poly-types in) another substitution
instance Substitutable Subst where  
  apply :: Subst -> Subst -> Subst
  apply sub to = zip keys (map (apply sub) vals)
    where
      (keys, vals) = unzip to
      
-- | Apply substitution to a type environment
instance Substitutable TypeEnv where  
  apply :: Subst -> TypeEnv -> TypeEnv
  apply sub gamma = zip keys (map (apply sub) vals)
    where
      (keys, vals) = unzip gamma
      
-- | Extend substitution with a new type assignment
extendSubst :: Subst -> TId -> Type -> Subst
extendSubst sub a t =
  let t'  = apply sub t
      sub' = apply [(a, t')] sub
  in  (a, t') : sub'
      
--------------------------------------------------------------------------------
-- Problem 2: Unification
--------------------------------------------------------------------------------
      
-- | State of the type inference algorithm      
data InferState = InferState { 
    stSub :: Subst -- ^ current substitution
  , stCnt :: Int   -- ^ number of fresh type variables generated so far
} deriving (Eq,Show)

-- | Initial state: empty substitution; 0 type variables
initInferState = InferState [] 0

-- | Fresh type variable number n
freshTV n = TVar ("a" ++ show n)
    
-- | Extend the current substitution of a state with a new type assignment   
extendState :: InferState -> TId -> Type -> InferState
extendState (InferState sub n) a t = InferState (extendSubst sub a t) n
        
-- | Unify a type variable with a type; 
--   if successful return an updated state, otherwise throw an error
unifyTVar :: InferState -> TId -> Type -> InferState
unifyTVar st a (TVar b) = if a == b then st else extendState st a (TVar b)
unifyTVar st a t = if elem a (freeTVars t) then throw (Error ("type error: cannot unify " ++ a ++ " and " ++ show t ++ " (occurs check)")) else extendState st a t
    
-- | Unify two types;
--   if successful return an updated state, otherwise throw an error
unify :: InferState -> Type -> Type -> InferState
unify st t1 t2 = case (t1, t2) of
  (TVar a, t2) -> unifyTVar st a t2
  (t1, TVar b) -> unifyTVar st b t1
  (TInt, TInt) -> st
  (TBool, TBool) -> st
  (TList t1, TList t2) -> unify st t1 t2
  (t1 :=> t2, t3 :=> t4) ->  let st1 = unify st t1 t3 in unify st1 (apply (stSub st1) t2) (apply (stSub st1) t4)
  _ -> throw (Error "type error: cannot unify")
--------------------------------------------------------------------------------
-- Problem 3: Type Inference
--------------------------------------------------------------------------------    

returnType :: Poly -> Type
returnType (Mono t1) = t1
returnType (Forall _ _) = throw (Error "Forall types not allowed!")

infer :: InferState -> TypeEnv -> Expr -> (InferState, Type)
infer st _   (EInt _)  = (st, TInt)
infer st _   (EBool _) = (st, TBool)

infer st gamma (EVar x) =
  let poly      = lookupVarType x gamma
      (n', ty') = instantiate (stCnt st) poly
      st'       = st { stCnt = n' }
  in (st', ty')

infer st gamma (ELam x body) =
  let tv             = freshTV (stCnt st)
      st'            = st { stCnt = stCnt st + 1 }
      gamma'         = extendTypeEnv x (Mono tv) gamma
      (stBody, tBody) = infer st' gamma' body
      tArg           = apply (stSub stBody) tv
  in (stBody, tArg :=> tBody)

infer st gamma (EApp e1 e2) =
  let (st1, t1) = infer st gamma e1
      (st2, t2) = infer st1 gamma e2
      tv        = freshTV (stCnt st2)
      st3       = st2 { stCnt = stCnt st2 + 1 }
      st4       = unify st3 t1 (t2 :=> tv)
      tRes      = apply (stSub st4) tv
  in (st4, tRes)

infer st gamma (ELet x e1 e2) =
  let tv        = freshTV (stCnt st)
      st1       = st { stCnt = stCnt st + 1 }
      gamma1    = extendTypeEnv x (Mono tv) gamma
      (st2, t1) = infer st1 gamma1 e1
      st3       = unify st2 (apply (stSub st2) tv) t1
      tx        = apply (stSub st3) tv
      sigma     = generalize (apply (stSub st3) gamma) tx
      gamma2    = extendTypeEnv x sigma gamma
  in infer st3 gamma2 e2

infer st gamma (EBin op e1 e2) = infer st gamma asApp
  where
    asApp = EApp (EApp opVar e1) e2
    opVar = EVar (show op)

infer st gamma (EIf c e1 e2) = infer st gamma asApp
  where
    asApp = EApp (EApp (EApp ifVar c) e1) e2
    ifVar = EVar "if"

infer st gamma ENil = infer st gamma (EVar "[]")

-- | Generalize type variables inside a type
generalize :: TypeEnv -> Type -> Poly
generalize gamma t = foldr Forall (Mono t) vars
  where
    vars = freeTVars t L.\\ freeTVars gamma

-- | Instantiate a polymorphic type into a mono-type with fresh type variables
instantiate :: Int -> Poly -> (Int, Type)
instantiate n s = helper n [] s
  where
    helper :: Int -> Subst -> Poly -> (Int, Type)
    helper n sub (Mono t)     = (n, apply sub t)
    helper n sub (Forall a s) = helper (n + 1) ((a, freshTV n) : sub) s

-- | Types of built-in operators and functions
preludeTypes :: TypeEnv
preludeTypes =
  [ ("+",    Mono (TInt :=> TInt :=> TInt))
  , ("-",    Mono (TInt :=> TInt :=> TInt))
  , ("*",    Mono (TInt :=> TInt :=> TInt))
  , ("/",    Mono (TInt :=> TInt :=> TInt))
  , ("==", Forall "a" (Mono (TVar "a" :=> TVar "a" :=> TBool)))
  , ("!=", Forall "a" (Mono (TVar "a" :=> TVar "a" :=> TBool)))
  , ("<",    Mono (TInt :=> TInt :=> TBool))
  , ("<=",   Mono (TInt :=> TInt :=> TBool))
  , ("&&",   Mono (TBool :=> TBool :=> TBool))
  , ("||",   Mono (TBool :=> TBool :=> TBool))
  , ("if",   Forall "a" (Mono (TBool :=> TVar "a" :=> TVar "a" :=> TVar "a")))
  , ("[]",   Forall "a" (Mono (TList (TVar "a"))))
  , (":",    Forall "a" (Mono (TVar "a" :=> TList (TVar "a") :=> TList (TVar "a"))))
  , ("head", Forall "a" (Mono (TList (TVar "a") :=> TVar "a")))
  , ("tail", Forall "a" (Mono (TList (TVar "a") :=> TList (TVar "a"))))
  ]
