-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Data.Map qualified as Map
import Syntax
import Types


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.
equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam param body -> do
    argTy <- fresh
    resTy <- fresh
    let env' = Env (Map.insert param argTy types)
    bodyEqs <- equations env' body resTy
    pure ((expected, argTy :-> resTy) : bodyEqs)
  App fun arg -> do
    argTy <- fresh
    funEqs <- equations env fun (argTy :-> expected)
    argEqs <- equations env arg argTy
    pure (funEqs ++ argEqs)
  If cond tr fl -> do
    condEqs <- equations env cond TBool
    trEqs <- equations env tr expected
    flEqs <- equations env fl expected
    pure (condEqs ++ trEqs ++ flEqs)

-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.
--
-- bindVar вынесен в where всей функции (а не одной клаузы), поэтому он
-- виден во всех ветках case.
unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify t1 t2 = case (t1, t2) of
  (TInt, TInt) -> pure mempty
  (TBool, TBool) -> pure mempty
  (TVar v, t) -> bindVar v t
  (t, TVar v) -> bindVar v t
  (a1 :-> r1, a2 :-> r2) -> do
    s1 <- unify a1 a2
    s2 <- unify (appSubstTy s1 r1) (appSubstTy s1 r2)
    pure (s2 <> s1)
  _ ->
    throwError $ "Невозможно унифицировать типы: " <> show t1 <> " и " <> show t2
  where
    bindVar v (TVar v') | v == v' = pure mempty
    bindVar v t
      | occurs v t =
          throwError $ "Бесконечный тип: переменная " <> show v <> " входит в " <> show t
      | otherwise =
          pure (substTyOf [(v, t)])

-- Входит ли типовая переменная в тип (проверка на бесконечный тип).
occurs :: TyName -> Ty -> Bool
occurs v (TVar w) = v == w
occurs v (a :-> b) = occurs v a || occurs v b
occurs _ _ = False


-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.
solve :: MonadError String m => [Equation] -> m SubstTy
solve [] = pure mempty
solve ((t1, t2) : eqs) = do
  s1 <- unify t1 t2
  let eqs' = map (\(l, r) -> (appSubstTy s1 l, appSubstTy s1 r)) eqs
  s2 <- solve eqs'
  pure (s2 <> s1)

-- 1.4. Главный тип замкнутого терма.
inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  rootTy <- fresh
  eqs <- equations (Env Map.empty) term rootTy
  subst <- solve eqs
  pure (appSubstTy subst rootTy)