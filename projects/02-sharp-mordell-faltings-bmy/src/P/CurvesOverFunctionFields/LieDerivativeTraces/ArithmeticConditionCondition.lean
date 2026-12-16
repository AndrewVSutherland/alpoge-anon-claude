import P.CurvesOverFunctionFields.LieDerivativeTraces.ArithmeticCondition
import P.CurvesOverFunctionFields.LieDerivativeTraces.Integral

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped NNReal Classical

set_option linter.unusedVariables false

def PlaceValuationIdentityCondition_4 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (P : PlaceImpl k F) (z : F), P.valuationIdentity z = 1 →
  (∀ i f g, P.aevalEqZero_4 z i (f + g) = P.aevalEqZero_4 z i f + P.aevalEqZero_4 z i g) ∧
  (∀ i (c : k) f, P.aevalEqZero_4 z i (c • f) = c * P.aevalEqZero_4 z i f) ∧
  (∀ (i j : ℤ) f, P.aevalEqZero_4 z i (z ^ j * f) = P.aevalEqZero_4 z (i - j) f) ∧
  (∀ i c, P.aevalEqZero_4 z i (algebraMap k F c) = if i = 0 then c else 0) ∧
  (∀ i f, P.oneLeFinrank i f ↔ ∀ l < i, P.aevalEqZero_4 z l f = 0) ∧
  (∀ i f, P.aevalEqZero_4 z i (X.D f / X.D z) = ((i + 1 : ℤ) : k) * P.aevalEqZero_4 z (i + 1) f) ∧
  (∀ f, P.oneLeFinrank 0 f → P.val f = P.aevalEqZero_4 z 0 f) ∧
  (∀ i j f g, P.oneLeFinrank i f → P.oneLeFinrank j g → P.aevalEqZero_4 z (i + j) (f * g) = P.aevalEqZero_4 z i f * P.aevalEqZero_4 z j g) ∧
  (∀ (n i : ℤ) q, P.oneLeFinrank (i - n * X.K P) q ↔ P.oneLeFinrank i (q / X.D z ^ n)) ∧
  ∀ f, X.finrankBound P f = P.aevalEqZero_4 z (-1) (f / X.D z)

def DerivationValuationIdentityCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X =>
  (∀ (d : Derivation ℤ k k) (f : F), ∃! a : Derivation ℤ F F, RedAlgebraMapMapAlgebraMapOnFunData d a ∧ a X.x = f) ∧
  (∀ f, RedAlgebraMapMapAlgebraMapOnFunData (0 : Derivation ℤ k k) (valuationIdentity_11 X f) ∧ ∀ h, valuationIdentity_11 X f h = f * X.D h) ∧
  (∀ n f g q, lieSub X n (valuationIdentity_11 X f) (lieSub X n (valuationIdentity_11 X g) q) - lieSub X n (valuationIdentity_11 X g) (lieSub X n (valuationIdentity_11 X f) q) =
    lieSub X n (valuationIdentity_11 X (f * X.D g - g * X.D f)) q) ∧
  ∀ (d : Derivation ℤ k k) a, RedAlgebraMapMapAlgebraMapOnFunData d a → (∀ a', RedAlgebraMapMapAlgebraMapOnFunData d a' → a' = a + valuationIdentity_11 X (a' X.x - a X.x)) ∧
    ∀ (n : ℤ) z q, X.D z ≠ 0 →
      lieSub X n a q / X.D z ^ n = a (q / X.D z ^ n) + n * (X.D (a z) / X.D z) * (q / X.D z ^ n)

def DerivationPlaceCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a →
  (∃ D N, ValuationConditionCondition a D (fun P : PlaceImpl k F => P.aevalIff_4) N) ∧ ∀ (P : PlaceImpl k F) z, P.valuationIdentity z = 1 →
    (∀ N : ℕ, P.oneLeFinrank (1 - N) (a z) → ∀ i h, P.oneLeFinrank i h → P.oneLeFinrank (i - N) (a h) ∧ ∀ n, P.oneLeFinrank (i - N) (lieSub X n a h)) ∧
    (P.oneLeFinrank 0 (a z) → ∀ h, (P.oneLeFinrank 0 h → P.oneLeFinrank 0 (a h)) ∧
      ∀ n, P.oneLeFinrank (-(n * X.K P)) h → P.oneLeFinrank (-(n * X.K P)) (lieSub X n a h)) ∧
    (∀ z', P.valuationIdentity z' = 1 → P.oneLeFinrank (X.K P) (a z' / X.D z' - a z / X.D z)) ∧
    ∀ n j l : ℤ, prodGt X n z P j (lieSub X n a (z ^ l * X.D z ^ n)) =
      P.aevalEqZero_4 z (j - l + 1) (a z) * ((l + n * (j - l + 1) : ℤ) : k)

def PlaceValuationIdentityCondition_16 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (n : ℤ) (z : PlaceImpl k F → F),
  (∀ P : PlaceImpl k F, P.valuationIdentity (z P) = 1) → ∃ Y : EvenAevalIdentityValuationData k F (PlaceImpl k F), (∀ P i q, Y.c P i q = prodGt X n (z P) P i q) ∧
    (∀ P i q, Y.G P i q ↔ P.oneLeFinrank (i - n * X.K P) q) ∧
    (∀ (Q : PlaceImpl k F) (v : PlaceImpl k F × ℕ →₀ k), ∃ q, ∀ y : PlaceImpl k F × ℕ, y.1 ≠ Q → Y.mNePolynomial q y = v y) ∧
    ∀ f, ∃ T : End k F, (∀ q, T q = lieSub X n (valuationIdentity_11 X f) q) ∧ Y.PermEquivPermData n T fun P i => P.aevalEqZero_4 (z P) i (f * X.D (z P))

def PlaceValuationIdentityCondition_19 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ f (D : Finset (PlaceImpl k F)) z N, D.Nonempty →
  ValuationConditionCondition (valuationIdentity_11 X f) D z N → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ, LinearIndependentSubmoduleCondition k q (X.R n 0) →
    SrcCompatAevalIffTgtData X n (valuationIdentity_11 X f) D z N q τ → τ = (ofSupportFiniteCoe n : k) * σ

def GenusPlaceCondition_2 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ n : ℤ,
  (2 ≤ genusImpl k F → 2 ≤ n → ∀ (P : PlaceImpl k F) z, P.valuationIdentity z = 1 → ∃ e, ValuationSubringSubfieldDerivation X n P z e) ∧
  ∀ (d : Derivation ℤ k k) a (D : Finset (PlaceImpl k F)) z N (e : PlaceImpl k F → ℕ → F) (r : ℕ) (q : Fin r → F),
    RedAlgebraMapMapAlgebraMapOnFunData d a → ValuationConditionCondition a D z N → (∀ P ∈ D, ValuationSubringSubfieldDerivation X n P (z P) (e P)) → Submodule.span k (Set.range q) = X.R n 0 →
      ∃ τ, ProdGtLieSubCondition X n a D z N e q τ

def DerivationPlaceCondition_2 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D D' : Finset (PlaceImpl k F)) z z'
  (N N' : ℕ), RedAlgebraMapMapAlgebraMapOnFunData d a → ValuationConditionCondition a D z N → D ⊆ D' → N < N' → (∀ P ∈ D, z' P = z P) → (∀ P ∈ D', P.valuationIdentity (z' P) = 1) →
    ValuationConditionCondition a D' z' N' ∧ ∀ n (e e' : PlaceImpl k F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ P ∈ D, e' P = e P) →
      (∀ P ∈ D', ValuationSubringSubfieldDerivation X n P (z' P) (e' P)) → (∀ i, q i ∈ X.R n 0) → ProdGtLieSubCondition X n a D z N e q τ →
        ProdGtLieSubCondition X n a D' z' N' e' q τ

def DepMatrixCondition : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) (u : k) a a'
  (D D' : Finset (PlaceImpl k F)) z z' N N', RedAlgebraMapMapAlgebraMapOnFunData d a → RedAlgebraMapMapAlgebraMapOnFunData (u • d) a' → ValuationConditionCondition a D z N → ValuationConditionCondition a' D' z' N' →
    Disjoint D D' → D'.Nonempty → ∃ σ : k, ∀ n ≥ (1 : ℤ), ∀ (r : ℕ) (q : Fin r → F) τ τ', LinearIndependentSubmoduleCondition k q (X.R n 0) →
      SrcCompatAevalIffTgtData X n a D z N q τ → SrcCompatAevalIffTgtData X n a' D' z' N' q τ' → τ' = u * τ + (ofSupportFiniteCoe n : k) * σ

def AppSubMatrixDistribSMulData : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (PlaceImpl k F)) z N n
  (r : ℕ) (q : Fin r → F) (g : Matrix (Fin r) (Fin r) k) τ, RedAlgebraMapMapAlgebraMapOnFunData d a → (∀ P ∈ D, P.valuationIdentity (z P) = 1) →
    (∀ i, q i ∈ X.R n 0) → g.det ≠ 0 → SrcCompatAevalIffTgtData X n a D z N q τ →
      SrcCompatAevalIffTgtData X n a D z N (fun i => ∑ j, g i j • q j) (τ + d g.det / g.det)

def DerivationPlaceCondition_3 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (D : Finset (PlaceImpl k F)) z N,
  RedAlgebraMapMapAlgebraMapOnFunData d a → ValuationConditionCondition a D z N → ∀ q ∈ X.R 2 0, flipCondition X a q = ∑ P ∈ D, P.aevalEqZero_4 (z P) (-1) (q / X.D (z P) ^ 2 * a (z P))

def DerivationCondition_17 : Prop := AlgebraMapCondition fun k F _ _ _ _ X =>
  ∃ θ : Derivation ℤ k k →ₗ[k] X.R 2 0 →ₗ[k] k, ∀ d a, RedAlgebraMapMapAlgebraMapOnFunData d a → ∀ q : X.R 2 0, flipCondition X a q = θ d q

def DerivationPlaceCondition_4 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (d : Derivation ℤ k k) a (y : PlaceImpl k F) (c : k),
  RedAlgebraMapMapAlgebraMapOnFunData d a → (∀ q ∈ X.R 2 0, flipCondition X a q = c * prodGt X 2 y.aevalIff_4 y 0 q) → ∃ a', RedAlgebraMapMapAlgebraMapOnFunData d a' ∧
    y.oneLeFinrank 0 (a' y.aevalIff_4 - c • y.aevalIff_4⁻¹) ∧ ∀ P : PlaceImpl k F, P ≠ y → P.oneLeFinrank 0 (a' P.aevalIff_4)

def DerivationCondition_16 : Prop := AlgebraMapCondition fun k F _ _ _ _ X => ∀ (j : CommAlgebraMapNeTopData k F F) (d d' : Derivation ℤ k k) a,
  (∀ c, d' (j.τ c) = j.τ (d c)) → RedAlgebraMapMapAlgebraMapOnFunData d a → ∃ a', RedAlgebraMapMapAlgebraMapOnFunData d' a' ∧ ∀ q ∈ X.R 2 0,
    j.σ q * X.D (j.σ X.x) ^ 2 ∈ X.R 2 0 → flipCondition X a' (j.σ q * X.D (j.σ X.x) ^ 2) = j.τ (flipCondition X a q)

def ValuationIdentityProdGtCondition : Prop := ∀ (L : Type) [Field L] (S : FintFieldAlgRedData L) (n : ℤ) (z : ∀ β : S.endInProof, S.K β.1),
  (∀ β : S.endInProof, β.2.valuationIdentity (z β) = 1) → ∃ Y : EvenAevalIdentityValuationData L (∀ i, S.K i) S.endInProof, (∀ β i q, Y.c β i q = prodGt_12 S n z β i q) ∧
    (∀ β i q, Y.G β i q ↔ β.2.oneLeFinrank (i - n * (S.X β.1).K β.2) (q β.1)) ∧
    (∀ (Q : ∀ i, PlaceImpl L (S.K i)) (v : S.endInProof × ℕ →₀ L), ∃ q, ∀ y : S.endInProof × ℕ, y.1.2 ≠ Q y.1.1 → Y.mNePolynomial q y = v y) ∧
    ∀ f, ∃ T : End L (∀ i, S.K i), (∀ q, T q = lieSubValuationIdentity S n f q) ∧
      Y.PermEquivPermData n T fun β i => β.2.aevalEqZero_4 (z β) i (f β.1 * (S.X β.1).D (z β))

def ProdGtCondition_2 : Prop := ∀ (L ι : Type) [Field L] (S : FintFieldAlgRedData L) (n : ℤ) z (Y : EvenAevalIdentityValuationData L (∀ i, S.K i) S.endInProof) (π : ι → S.endInProof)
  (D : Finset ι) (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i), 1 ≤ n →
  (∀ β i f, Y.c β i f = prodGt_12 S n z β i f) → (∀ β i f, Y.G β i f ↔ β.2.oneLeFinrank (i - n * (S.X β.1).K β.2) (f β.1)) →
  (∀ (Q : ∀ i, PlaceImpl L (S.K i)) (v : S.endInProof × ℕ →₀ L), ∃ f, ∀ y : S.endInProof × ℕ, y.1.2 ≠ Q y.1.1 → Y.mNePolynomial f y = v y) →
  InjOnRangeBoundCondition S π D → (∀ x ∈ D, SingleFinsuppCondition S n (π x) z (e x)) → LinearIndependentSubmoduleCondition L q (S.mvPowerSeries_2 n 0) → ∃ Γ, Y.MaxCandidateOrderCondition n S.rangeBound Γ π D e q

def ArithmeticCondition_669 : Prop := ∀ (L ι : Type) [Field L] (S : FintFieldAlgRedData L) f (π : ι → S.endInProof) (D : Finset ι) z N, InjOnRangeBoundCondition S π D →
  ValuationIdentityImageCondition S f π D z N → ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
    LinearIndependentSubmoduleCondition L q (S.mvPowerSeries_2 n 0) → (∀ x ∈ D, SingleFinsuppCondition S n (π x) z (e x)) → ProdGtCondition S n f π D z N e q τ →
      2 * τ = (ofSupportFiniteCoe n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.rangeBound, hkjInProof S f z β

def PairSubCondition_2 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M =>
  (∀ c, b c ≤ 1 ↔ ∃ l : L, CondSuccCondition b c l) ∧ (∀ c (l l' : L), CondSuccCondition b c l → CondSuccCondition b c l' → l = l') ∧
  (∀ c c' (l l' : L), CondSuccCondition b c l → CondSuccCondition b c' l' → CondSuccCondition b (c + c') (l + l') ∧ CondSuccCondition b (c * c') (l * l')) ∧
  (∀ i c (l : L) f, CondSuccCondition b c l → M.v i f ≤ 1 → M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f) ∧
  (∀ i f g (n : ℤ), M.v i f ≤ 1 → M.v i g = 1 → M.red i (f * g ^ n) = M.red i f * M.red i g ^ n) ∧
  (∀ i (κ : Type) (s : Finset κ) (f : κ → F), (∀ x ∈ s, M.v i (f x) ≤ 1) →
    M.v i (∑ x ∈ s, f x) ≤ 1 ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x)) ∧
  (∀ (β : S.endInProof) (n : ℤ) q, M.v β.1 (q / X.D (M.par β) ^ n) = M.mvPolynomialEqEval_2 X n β.1 q ∧ (M.mvPolynomialEqEval_2 X n β.1 q ≤ 1 →
    M.red β.1 (q / X.D (M.par β) ^ n) = M.ratFuncEqTop X n q β.1 / (S.X β.1).D (redPar M β) ^ n)) ∧
  (∀ E E', M.push (E + E') = M.push E + M.push E') ∧
  (∀ x j, M.push (Finsupp.single x j) = Pi.single (M.sp x).1 (Finsupp.single (M.sp x).2 j)) ∧
  ∀ D₀ : Finset (PlaceImpl Ω F), ∃ D, InjOnRangeBoundCondition S M.sp D ∧ Disjoint D₀ D

def RangeBoundValuationIdentityCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.rangeBound →
  x.valuationIdentity (cenImpl M x) = 1 ∧ X.D (cenImpl M x) = X.D (M.par (M.sp x)) ∧ M.v (M.sp x).1 (cenImpl M x) = 1 ∧
  M.red (M.sp x).1 (cenImpl M x) = redPar M (M.sp x) ∧
  (∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.oneLeFinrank 0 h) →
    ∀ i, CondSuccCondition b (x.aevalEqZero_4 (cenImpl M x) i h) ((M.sp x).2.aevalEqZero_4 (redPar M (M.sp x)) i (M.red (M.sp x).1 h))) ∧
  ∀ (n : ℤ) q, M.mvPolynomialEqEval_2 X n (M.sp x).1 q ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.oneLeFinrank (-(n * X.K y)) q) →
    ∀ i, CondSuccCondition b (prodGt X n (cenImpl M x) x i q) (prodGt_12 S n (redPar M) (M.sp x) i (M.ratFuncEqTop X n q))

def RedCondition_2 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ (d : Derivation ℤ Ω Ω) a i, IntegrableLogCondition_2 b d →
  Flat L b d → RedAlgebraMapMapAlgebraMapOnFunData d a → M.v i (a (M.z i)) ≤ 1 →
    (∀ h, M.v i h ≤ 1 → M.red i (a h) = redInProof_2 M a i * (S.X i).D (M.red i h)) ∧
    ∀ n q, M.mvPolynomialEqEval_2 X n i q ≤ 1 → M.mvPolynomialEqEval_2 X n i (lieSub X n a q) ≤ 1 ∧
      M.ratFuncEqTop X n (lieSub X n a q) i = lieSubValuationIdentity S n (redInProof_2 M a) (M.ratFuncEqTop X n q) i

def IntegralFlatCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ValuationIdentityImageCondition S (redInProof_2 M a) M.sp D (redPar M) N ∧
  (∀ x ∈ D, CondSuccCondition b (x.aevalEqZero_4 (cenImpl M x) 1 (a (cenImpl M x))) (hkjInProof S (redInProof_2 M a) (redPar M) (M.sp x))) ∧
  ∀ β ∈ S.rangeBound, ∀ c, ParTopCondition_2 M β c →
    CondSuccCondition b (d c / c) (hkjInProof S (redInProof_2 M a) (redPar M) β + hkjInProof S (redInProof_2 M a) (redPar M) (S.topInProof β))

def SubmoduleUnivCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ (W : Submodule Ω F) (h s : S.ι → F),
  Module.Finite Ω W → ∃ w₀ ∈ W, ∀ w ∈ W,
    (Finset.univ.sup fun i => M.v i (h i - w₀ * s i)) ≤ Finset.univ.sup fun i => M.v i (h i - w * s i)

def RedParRangeBoundCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ D, InjOnRangeBoundCondition S M.sp D → ∃ N₀ : ℕ, ∀ N ≥ N₀,
  ∀ f, ValuationIdentityImageCondition S f M.sp D (redPar M) N → (∀ β ∈ S.rangeBound, hkjInProof S f (redPar M) β + hkjInProof S f (redPar M) (S.topInProof β) = 0) →
    ∃ w, ValuationConditionCondition (valuationIdentity_11 X w) D (cenImpl M) N ∧ (∀ i, M.v i (valuationIdentity_11 X w (M.z i)) ≤ 1) ∧ redInProof_2 M (valuationIdentity_11 X w) = f

def BoundedDegreeCondition_8 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ d D, IntegrableLogCondition_2 b d → InjOnRangeBoundCondition S M.sp D →
  ∃ a N, Integral M b d a D N

def RangeBoundCenCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ n ≥ (2 : ℤ), ∀ x, M.sp x ∉ S.rangeBound →
  ∃ e, ValuationSubringSubfieldDerivation X n x (cenImpl M x) e ∧ (∀ j i, M.mvPolynomialEqEval_2 X n i (e j) ≤ 1) ∧
    SingleFinsuppCondition S n (M.sp x) (redPar M) fun j => M.ratFuncEqTop X n (e j)

def SubmoduleSpanCondition_18 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = X.R n 0 → UnivSupCondition b (sSupInProof X n b) q → LinearIndependentSubmoduleCondition L (fun j => M.ratFuncEqTop X n (q j)) (S.mvPowerSeries_2 n 0)

def IntegralFlatCondition_2 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : PlaceImpl Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    UnivSupCondition b (sSupInProof X n b) q → (∀ x ∈ D, ValuationSubringSubfieldDerivation X n x (cenImpl M x) (e x) ∧ ∀ j i, M.mvPolynomialEqEval_2 X n i (e x j) ≤ 1) →
    ProdGtLieSubCondition X n a D (cenImpl M) N e q τ → ∃ l, CondSuccCondition b τ l ∧
      ProdGtCondition S n (redInProof_2 M a) M.sp D (redPar M) N (fun x j => M.ratFuncEqTop X n (e x j)) (fun j => M.ratFuncEqTop X n (q j)) l

def PlaceFlatCondition_2 : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => S.GenusRangeBoundCondition → ∀ d (D₀ : Finset (PlaceImpl Ω F))
  (ρ : S.endInProof → L), IntegrableLogCondition_2 b d → Flat L b d → (∀ β ∈ S.rangeBound, ∃ c, ParTopCondition_2 M β c ∧ CondSuccCondition b (d c / c) (ρ β)) →
    ∃ (a : Derivation ℤ F F) (D : Finset (PlaceImpl Ω F)) (N : ℕ) (σ : L), RedAlgebraMapMapAlgebraMapOnFunData d a ∧ D.Nonempty ∧ Disjoint D₀ D ∧
      ValuationConditionCondition a D (cenImpl M) N ∧ ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (q : Fin r → F), Submodule.span Ω (Set.range q) = X.R n 0 →
        UnivSupCondition b (sSupInProof X n b) q → ∃ τ, SrcCompatAevalIffTgtData X n a D (cenImpl M) N q τ ∧
          CondSuccCondition b (4 * τ) ((ofSupportFiniteCoe n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.rangeBound, ρ β)

def SSupFlatCondition : Prop := GenusFrameCondition fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a, IntegrableLogCondition_2 b d → RedAlgebraMapMapAlgebraMapOnFunData d a → ∀ q ∈ X.R 2 0,
  b (flipCondition X a q) ≤ sSupInProof X 2 b q ∧ (Flat L b d → S.rangeBound = ∅ → sSupInProof X 2 b q ≤ 1 → b (flipCondition X a q) < 1)

def GenusConditionValuationCondition : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ b, C.ValuationCondition b → ∃ (r : ℕ) (q : Fin r → F),
  Submodule.span Ω (Set.range q) = C.X.R 2 0 ∧ UnivSupCondition b.1 (C.ν 2 b) q ∧ ∀ γ i, C.ρ γ (q i) = q i

def ArithmeticCondition_611 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∀ (τ : Ω) (φ : FieldPointAbsoluteValueStrictData L t → ℚ), (∀ b, AlgebraMapCondition_18 b τ (φ b)) →
    (∀ (b : FieldPointAbsoluteValueStrictData L t) ρ, AlgebraMapCondition_18 b τ ρ → ρ = φ b) ∧ SubmoduleColIdentityCondition (fun b => (φ b : ℝ)) ∧ eNNRealLeBall (fun b => (φ b : ℝ)) = 0

def StepSubmoduleSystemCondition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t →
  ∃ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap L Ω c) = 0) ∧ ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ u : Ω, IntegrableLogCondition_2 b.1 (u • d) ∧
    (∀ c, c ≠ 0 → ∃ ρ : ℚ, logLeNatAbs (b.1 c) = ρ ∧ b.1 (u * d c / c - ρ) < 1) ∧
    ∀ τ (ρ : ℚ), b.1 (u * τ - ρ) < 1 → AlgebraMapCondition_18 b τ ρ

def DepSubalgebraEndDegreeDepData : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ n ≥ (2 : ℤ), ∀ (r r' : ℕ) (e : Fin r → F)
  (e' : Fin r' → F), LinearIndependentSubmoduleCondition Ω e (C.X.R n 0) → LinearIndependentSubmoduleCondition Ω e' (C.X.R 2 0) → ∃ τ : Ω, ∀ (b : FieldPointAbsoluteValueStrictData L t) (S : FintFieldAlgRedData L)
    (M : EtaleCoordinates Ω F S), IdealMvPolynomialCutMoveData C.X b.1 M → S.GenusRangeBoundCondition → ∃ ρ : ℚ, AlgebraMapCondition_18 b τ ρ ∧
      (ρ : ℝ) = 13 * logLeNatAbs (integralIdentity Ω (C.ν n b) e) - ofSupportFiniteCoe n * logLeNatAbs (integralIdentity Ω (C.ν 2 b) e') +
        (13 * (n * (n - 1) / 2 : ℝ) - ofSupportFiniteCoe n) * M.disjointUnionImpl

def EndConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4
def EndConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → DerivationValuationIdentityCondition
def EndConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition
def EndConditionCondition_8 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → PlaceValuationIdentityCondition_16
def EndConditionCondition_9 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → EndCondition → PlaceValuationIdentityCondition_16 → PlaceValuationIdentityCondition_19
def ArithmeticCondition_297 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → GenusPlaceCondition_2
def DerivationConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → DerivationPlaceCondition_2
def FilterConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition_2 → PlaceValuationIdentityCondition_19 → DepMatrixCondition
def DerivationConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → MatrixPosDefCondition_7 → AppSubMatrixDistribSMulData
def DerivationConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → DerivationPlaceCondition_3
def DerivationConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → DerivationPlaceCondition_3 → DerivationCondition_17
def DerivationConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → DerivationPlaceCondition_3 → DerivationPlaceCondition_4
def DerivationConditionEndCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → DerivationPlaceCondition_3 → DerivationCondition_16
def DerivationConditionEndCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition_3 → DerivationCondition_17 → DerivationPlaceCondition_4 → DerivationCondition_16 → FrameDerivationCondition
def EndConditionCondition_13 : Prop := PlaceValuationIdentityCondition_16 → ValuationIdentityProdGtCondition
def EndConditionCondition_11 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → ProdGtCondition_2
def EndConditionRedConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → EndCondition → ValuationIdentityProdGtCondition → ProdGtCondition_2 → ArithmeticCondition_669
def RedConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PairSubCondition_2
def RedConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → PairSubCondition_2 → RangeBoundValuationIdentityCondition
def GroundRedConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → DerivationValuationIdentityCondition → PairSubCondition_2 → RedCondition_2
def RedConditionCondition_2 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → PairSubCondition_2 → RangeBoundValuationIdentityCondition → RedCondition_2 → IntegralFlatCondition
def ArithmeticCondition_117 : Prop := NormValuationMeanVData → SubmoduleUnivCondition
def ArithmeticCondition_219 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → RangeBoundGenusCondition → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → PairSubCondition_2 →
  RangeBoundValuationIdentityCondition → RedParRangeBoundCondition
def ArithmeticCondition_312 : Prop := CardInjectiveSupportMonomialPrimes → PlaceValuationIdentityCondition_4 → DerivationValuationIdentityCondition → DerivationPlaceCondition → PairSubCondition_2 → RangeBoundValuationIdentityCondition → IntegralFlatCondition → SubmoduleUnivCondition → RedParRangeBoundCondition →
  BoundedDegreeCondition_8
def RedConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → RangeBoundGenusCondition → PlaceValuationIdentityCondition_4 → PairSubCondition_2 → RangeBoundValuationIdentityCondition → RangeBoundCenCondition
def LamConditionCondition : Prop := SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PairSubCondition_2 → SubmoduleSpanCondition_18
def RedConditionDerivationCondition : Prop := CardInjectiveSupportMonomialPrimes → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → PairSubCondition_2 → RangeBoundValuationIdentityCondition → RedCondition_2 → IntegralFlatCondition → IntegralFlatCondition_2
def DerivationConditionRedCondition_2 : Prop := GenusPlaceCondition_2 → ArithmeticCondition_669 → PairSubCondition_2 → IntegralFlatCondition → BoundedDegreeCondition_8 → RangeBoundCenCondition → SubmoduleSpanCondition_18 → IntegralFlatCondition_2 →
  PlaceFlatCondition_2
def DerivationConditionRedCondition : Prop := CardInjectiveSupportMonomialPrimes → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → PlaceValuationIdentityCondition_4 → DerivationPlaceCondition → DerivationPlaceCondition_3 → DerivationCondition_17 → PairSubCondition_2 → RangeBoundValuationIdentityCondition →
  RedCondition_2 → IntegralFlatCondition → BoundedDegreeCondition_8 → SSupFlatCondition
def DerivativeConditionCondition_3 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → SubgroupCoreConditionCondition → GenusConditionSubmoduleCondition → GenusConditionValuationCondition
def DerivativeConditionCondition_4 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → DerivativeCondition
def DerivativeConditionCondition_2 : Prop := NormValuationMeanVData → GenusConditionEtaleCoordinates_2 → FrameDerivationCondition → DerivativeCondition → SSupFlatCondition → GenusConditionValuationCondition → GenusConditionDerivationCondition
def DerivativeConditionCondition_5 : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → ArithmeticCondition_611
def DerivativeConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → DerivativeCondition → StepSubmoduleSystemCondition
def SchemeSettingIsCMConditionCondition : Prop := CardInjectiveSupportMonomialPrimes → NormValuationMeanVData → SkelGaussSumVertexParData → GenusConditionSubmoduleCondition → DerivationValuationIdentityCondition → DerivationPlaceCondition → GenusPlaceCondition_2 → DepMatrixCondition →
  AppSubMatrixDistribSMulData → PlaceFlatCondition_2 → StepSubmoduleSystemCondition → DepSubalgebraEndDegreeDepData
def ArithmeticConditionCondition_59 : Prop := NormValuationMeanVData → GenusConditionEtaleCoordinates → GenusConditionSubmoduleCondition → ArithmeticCondition_611 → DepSubalgebraEndDegreeDepData → GenusConditionDeltaCondition

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
