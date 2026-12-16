import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace StepsShapeTheory

theorem submoduleEqZ_4 {σ : Type} [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) : submoduleInProof_42 Z α γ 1 0 = Z := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [submoduleInProof_42]
  · simp [submoduleInProof_42, Function.update_of_ne hx]

theorem addIdentity_1174 {σ : Type} [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) (β χ : ℤ) :
    submoduleInProof_42 Z α γ β χ = fun x ω =>
      (fun (x : σ) (v : σ → ℤ) => if x = α then β * v α + χ * v γ else v x) x fun y => Z y ω := by
  funext x ω
  by_cases hx : x = α
  · subst hx
    simp [submoduleInProof_42]
  · simp [submoduleInProof_42, hx, Function.update_of_ne hx]

theorem submoduleEqZ_6 {σ : Type} (g : subgroupEquiv) (Z : σ → submoduleInProof_16) : submoduleInProof_21 g⁻¹ (submoduleInProof_21 g Z) = Z := by
  funext α
  exact ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g (Z α)

theorem existsDepSubmatrixIdentity {ι : Type} {dep : ι → ℕ} {l : ι} (hl : dep l = 1) :
    ∃ b₀ : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity b₀ = l ∧ G.FamElimInrDepNilData.matrixDep b₀ = 0 ∧ ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = b₀ := by
  refine ⟨⟨(l, 0), by show 0 < dep l; omega⟩, rfl, rfl, ?_⟩
  rintro ⟨⟨l', j⟩, hj⟩ hβ
  have hl' : l' = l := hβ
  subst hl'
  have hj' : j < dep l' := hj
  have hj0 : j = 0 := by omega
  subst hj0
  rfl

theorem submoduleEqFinrankIdentity_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (F : matrixInProof_2 dep → submoduleInProof_16) (z : ι → ℤ) (l : ι)
    (b₀ : FamElimInrDepNilData dep) (hb₀ : G.FamElimInrDepNilData.submatrixIdentity b₀ = l) (huniq : ∀ β : FamElimInrDepNilData dep, G.FamElimInrDepNilData.submatrixIdentity β = l → β = b₀) :
    submoduleInProof_42 (G.finrankIdentity dep z F) (b₀, false) (b₀, true) 1 (-z l) = G.finrankIdentity dep (Function.update z l 0) F := by
  funext x ω
  obtain ⟨β, e⟩ := x
  cases e with
  | true => simp [submoduleInProof_42, G.finrankIdentity]
  | false =>
    by_cases hβ : β = b₀
    · subst hβ
      simp [submoduleInProof_42, G.finrankIdentity, hb₀]
    · have hl : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h => hβ (huniq β h)
      simp [submoduleInProof_42, G.finrankIdentity, hβ, hl]

end StepsShapeTheory

theorem varArithmeticDep_8 : DepConditionLiouvilleCondition_6 := by
  intro varArithmetic liouvilleInProof liouvilleInProof_4 arithmeticCondition liouvilleInProof_2 liouvilleInProof_9 liouvilleInProof_19 liouvilleInProof_20 liouvilleInProof_8 liouvilleInProof_7
  intro A d n ι _ _ K dep τ a hasFDerivAtIdentity shape V z l u g b s hz hDepPos_3 hzlImpl hu hg0 hgQImpl hs
  have hN : K.LamLowDepData := hasFDerivAtIdentity.num
  obtain ⟨b₀, hSigInProof_3, hSigInProof_4, hSigInProof_5⟩ := StepsShapeTheory.existsDepSubmatrixIdentity hDepPos_3
  have hsbImpl : ∀ β, s β = if β = b₀ then 1 else 0 := by
    intro β
    rw [hs β]
    by_cases hβ : β = b₀
    · subst hβ
      simp [hSigInProof_3]
    · have hFalseIdentity_2 : G.FamElimInrDepNilData.submatrixIdentity β ≠ l := fun h => hβ (hSigInProof_5 β h)
      simp [hβ, hFalseIdentity_2]
  have hwk : ∀ β, s β ≤ 1 ∧ (0 : FamElimInrDepNilData dep → ℝ≥0) β ≤ 1 := by
    intro β
    rw [hsbImpl β]
    constructor
    · split_ifs <;> simp
    · simp
  have hInlIdentity_28 : DepCondition_2 s (0 : FamElimInrDepNilData dep → ℝ≥0) := ⟨hwk, b₀, Or.inl (by rw [hsbImpl b₀, if_pos rfl]; norm_num)⟩
  have mk := arithmeticCondition K hN
  have rk := liouvilleInProof_2 K hN (matrixInProof_2 dep)
  have pderivGt := liouvilleInProof K dep τ hN shape
  have existsCastSubmatrix := liouvilleInProof_4 K dep τ hN shape
  obtain ⟨-, -, locSubmodule, -, unfoldLeTrans, -⟩ := varArithmetic.var
  obtain ⟨e1, e2, -⟩ := varArithmetic.steps
  have powBoundInProof_10 := varArithmetic.exact.powBoundInProof_10
  obtain ⟨hFilterGt, hrp, hD, -, -⟩ := V.rep s 0 hwk
  have hilImpl : SubMembershipCondition (fun j : Fin n => G.wt dep s 0 ((b₀, false), j))
      (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) := by
    have e₁ : (fun j : Fin n => G.wt dep s 0 ((b₀, false), j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep b₀) (0 + 1) := by
      funext j
      simp [G.wt, depInProof_3, hSigInProof_4, hsbImpl]
    have e₀ : (fun j : Fin n => G.wt dep s 0 ((b₀, true), j)) = depInProof_3 (G.FamElimInrDepNilData.matrixDep b₀) 0 := by
      funext j
      simp [G.wt, depInProof_3, hSigInProof_4]
    rw [e₁, e₀]
    exact pderivGt.lamBound_6 b₀ 0
  have hsum : ∑ x, (G.wt (n := n) dep s 0 x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
    have h₁ := (existsCastSubmatrix.depInProof_13 1 s 0 hwk).2
    have h₂ := hN.powLeF (i := 1) (j := 28) (by norm_num)
    have h₃ := hN.starPos
    rw [pow_one] at h₂
    linarith
  have hPolynomialMembership : K.SubmoduleFactorialBoundCardSizesData (submoduleInProof_21 (a.mv z) a.F) a.wittVector_4 (b₀, false) (b₀, true) (G.wt dep s 0) (a.mv z • V.x s 0) :=
    { hElimGt := locSubmodule a.F a.wittVector_4 0 a.hElimGt (a.mv z)
      factorialBound := fun δ => (a.size δ).2
      card := pderivGt.card.2.2
      ne := by simp
      completionIdentity := a.completionIdentity b₀
      cardGt_2 := (mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).2.2.2.1 hFilterGt
      residueEqZero := rk.mv a.F _ _ _ _ _ (a.mv z) a.hElimGt.1 hrp
      ilImpl := hilImpl
      sum := hsum }
  obtain ⟨h, hrep, hcon⟩ := hasFDerivAtIdentity.con _ _ _ _ _ _ hPolynomialMembership
  have hq : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have hExpEqBy_34 : ((z l : ℤ) : ℝ) ≤ Real.exp (3 * K.J) := by
    have h₁ := hz l
    have h₂ : ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l = Real.exp (a.PrimrecConstCondition l * Real.log (a.q : ℕ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    have h₃ : a.PrimrecConstCondition l * Real.log (a.q : ℕ) ≤ 2 * K.J := (a.valuationBound l).2
    have h₄ : K.J / (K.Q : ℝ) ^ 12 ≤ K.J := div_le_self hN.valuePos_3.le (hN.oneLeLam 12)
    calc ((z l : ℤ) : ℝ) ≤ |((z l : ℤ) : ℝ)| := le_abs_self _
      _ ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := h₁
      _ = Real.exp (a.PrimrecConstCondition l * Real.log (a.q : ℕ) + K.J / (K.Q : ℝ) ^ 12) := by rw [h₂, Real.exp_add]
      _ ≤ Real.exp (3 * K.J) := Real.exp_le_exp.2 (by linarith)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = z l := ⟨(z l).toNat, Int.toNat_of_nonneg hzlImpl.le⟩
  have hLtMinIdentity : 0 < s₀ := by omega
  have hByIdentity_216 : u ∣ s₀ := by
    rw [← hs₀] at hu
    exact Int.natCast_dvd_natCast.mp hu
  have hSigInProof : (s₀ : ℝ) = ((z l : ℤ) : ℝ) := by
    rw [← hs₀]
    simp
  have hExpIdentity_51 : (s₀ : ℝ) ≤ Real.exp (3 * K.J) := hSigInProof ▸ hExpEqBy_34
  have hLogEqLogNatCastNonneg_20 : 0 ≤ Real.log u := Real.log_natCast_nonneg u
  have logNumberField_4 : Real.log u ≤ 3 * K.J := by
    rcases Nat.eq_zero_or_pos u with hu0 | hu0
    · rw [hu0, Nat.cast_zero, Real.log_zero]
      linarith [hN.valuePos_3]
    · have hle : (u : ℝ) ≤ s₀ := by exact_mod_cast Nat.le_of_dvd hLtMinIdentity hByIdentity_216
      rw [Real.log_le_iff_le_exp (by exact_mod_cast hu0)]
      linarith
  have hk2Impl : 2 ≤ K.k := hN.nodes.1
  have hkInProof : 0 < K.k := by omega
  have hValueEqZero_15 : (0 : ℝ) < K.k := by exact_mod_cast hkInProof
  obtain ⟨hC₁, hC₂, hCPos, -⟩ := hN.mulBoundInProof_13
  have hConstantCoeffEqZero : 0 ≤ g * K.sig := mul_nonneg hg0 hN.sigPosInProof.le
  have hOneBoundIdentity_6 : 1 ≤ K.erImpl 4 := hN.oneBound_7 (by norm_num)
  have hMulEqBy_21 : (K.k : ℝ) * (2 * K.erImpl 60) ≤ K.k * K.erImpl 52 := by
    have h₁ := hN.mulBoundInProof_6 (i := 59) (j := 60) (by norm_num)
    have h₂ := hN.powLePowOfLeOneInvPosLe (i := 52) (j := 59) (by norm_num)
    have h₃ := hN.valuePos_4 60
    exact mul_le_mul_of_nonneg_left (by linarith) hValueEqZero_15.le
  have hExpPosIdentity_2 : (K.k : ℝ) * (2 * K.erImpl 60) ≤ K.k * K.erImpl 50 := by
    have h₁ := hN.powLePowOfLeOneInvPosLe (i := 50) (j := 52) (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hValueEqZero_15.le
    linarith
  have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 := by
    have := hN.powBoundInProof_13 (i := 0) (j := 10) (by norm_num)
    simp at this
    omega
  have hPowEqBy_38 : 3 + (2 + 2) ≤ K.Q ^ 9 ∧ (2 + 2) + 3 ≤ K.Q ^ 9 := by
    have := hN.powBoundInProof_13 (i := 0) (j := 9) (by norm_num)
    simp at this
    omega
  obtain ⟨c, hc₁, hc₂, hAlgebraMapLeT⟩ := hcon s₀ u ⌈g * K.sig⌉₊ (K.k * ⌈K.erImpl 4⌉₊)
    ((K.k : ℤ) * V.subMembership s 0 b - ((K.k * ⌈K.erImpl 4⌉₊ : ℕ) : ℤ)) hLtMinIdentity hByIdentity_216 (Nat.mul_pos hkInProof hCPos)
  have hMaxEqLeTrans_3 : (K.k : ℤ) * V.subMembership s 0 b - (K.k : ℤ) * (⌈K.erImpl 4⌉₊ : ℤ) < c := by
    push_cast at hc₁
    linarith
  have hMaxEqLeTrans_4 : c ≤ (K.k : ℤ) * V.subMembership s 0 b := by
    push_cast at hc₂
    linarith
  have hLevelEqBy_2 : (K.k : ℝ) * (V.subMembership s 0 b : ℝ) - (K.k : ℝ) * (⌈K.erImpl 4⌉₊ : ℝ) < c := by exact_mod_cast hMaxEqLeTrans_3
  have hLevelEqBy : (c : ℝ) ≤ (K.k : ℝ) * (V.subMembership s 0 b : ℝ) := by exact_mod_cast hMaxEqLeTrans_4
  have hAevalIdentity_42 : -(⌈K.erImpl 4⌉₊ : ℝ) ≤ (c : ℝ) / K.k - V.subMembership s 0 b ∧ (c : ℝ) / K.k - V.subMembership s 0 b ≤ 0 := by
    have e : (c : ℝ) / K.k - V.subMembership s 0 b = ((c : ℝ) - K.k * V.subMembership s 0 b) / K.k := by
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hValueEqZero_15]
      linarith
    · rw [div_le_iff₀ hValueEqZero_15]
      linarith
  have hSubMembershipEqBy : |(c : ℝ) / K.k - V.subMembership s 0 b| ≤ 2 * K.erImpl 4 := by
    rw [abs_le]
    constructor <;> linarith [hAevalIdentity_42.1, hAevalIdentity_42.2]
  have hw₁ := V.subInProof s 0 b
  have hw₂ := V.subInProof s 0 (b - g)
  have hG₁ : g * K.sig ≤ (⌈g * K.sig⌉₊ : ℝ) := Nat.le_ceil _
  have hG₂ : (⌈g * K.sig⌉₊ : ℝ) < g * K.sig + 1 := Nat.ceil_lt_add_one hConstantCoeffEqZero
  have hSigIdentity : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) = (c : ℝ) - (⌈g * K.sig⌉₊ : ℝ) * (K.k : ℝ) := by
    push_cast
    ring
  have hSigEqBy : |(((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k - V.subMembership s 0 (b - g)| ≤ 5 * K.erImpl 4 := by
    have e : (((c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ) : ℤ)) : ℝ) / K.k = (c : ℝ) / K.k - ⌈g * K.sig⌉₊ := by
      rw [hSigIdentity]
      field_simp
    rw [e, abs_le]
    have hb : (b - g) * K.sig = b * K.sig - g * K.sig := by ring
    constructor <;> linarith [hAevalIdentity_42.1, hAevalIdentity_42.2, hw₁.1, hw₁.2, hw₂.1, hw₂.2]
  have hCastZeroIdentity := hrep 0 (by rw [Nat.cast_zero]; exact (Real.exp_pos _).le)
  rw [Nat.cast_zero, neg_zero, StepsShapeTheory.submoduleEqZ_4] at hCastZeroIdentity
  have hFinrankIdentityGeDep : K.subsemiringMvPolynomial (G.finrankIdentity dep z a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h 0) (K.k * K.erImpl 52) 90 2 :=
    rk.mono _ _ _ _ _ _ _ _ _ (rk.off _ _ _ _ _ 97 _ (a.submoduleMatrixDep z hz) hCastZeroIdentity) hMulEqBy_21 (by norm_num) le_rfl
  have hback := rk.mv _ _ _ _ _ _ (a.mv z)⁻¹ hPolynomialMembership.hElimGt.1 hCastZeroIdentity
  rw [StepsShapeTheory.submoduleEqZ_6] at hback
  have hHL := liouvilleInProof_19 a hN shape K.k s 0 ((a.mv z)⁻¹ • h 0) hkInProof hwk
    (rk.mono _ _ _ _ _ _ _ _ _ hback hExpPosIdentity_2 (by norm_num) hAevalNeZero_4)
  rw [(mk.mv (a.mv z)⁻¹ (h 0) hCastZeroIdentity.1.1).1] at hHL
  rw [(mk.mv (a.mv z) (V.x s 0) (V.fin s 0)).1] at hAlgebraMapLeT
  have hSubmodule_7 : subalgebraMvPolynomial (submoduleInProof_42 (submoduleInProof_21 (a.mv z) a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ)))
      (submoduleInProof_42 (G.finrankIdentity dep z a.F) (b₀, false) (b₀, true) 1 (-(s₀ : ℤ))) K.π := by
    rw [StepsShapeTheory.addIdentity_1174, StepsShapeTheory.addIdentity_1174]
    exact unfoldLeTrans _ _ _ (a.submoduleMatrixDep z hz)
      (fun x v => if x = (b₀, false) then 1 * v (b₀, false) + -(s₀ : ℤ) * v (b₀, true) else v x)
  have hFrameGeDep := rk.off _ _ _ _ _ 97 _ hSubmodule_7 (hrep s₀ hExpIdentity_51)
  rw [hs₀, StepsShapeTheory.submoduleEqFinrankIdentity_2 a.F z l b₀ hSigInProof_3 hSigInProof_5] at hFrameGeDep
  have hcondImpl : ∀ β, s β ≤ (0 : FamElimInrDepNilData dep → ℝ≥0) β ∨ Function.update z l 0 (G.FamElimInrDepNilData.submatrixIdentity β) = 0 := by
    intro β
    by_cases hβ : G.FamElimInrDepNilData.submatrixIdentity β = l
    · right
      rw [hβ]
      simp
    · left
      rw [hs β, if_neg hβ]
      simp
  have hDepEqBy_2 : K.subsemiringMvPolynomial (G.finrankIdentity dep (0 : ι → ℤ) a.F) ((K.k : ℝ≥0) • G.wt dep s 0) (h s₀) (K.k * (2 * K.erImpl 60)) 97 2 := by
    rw [liouvilleInProof_9 K a.F (0 : ι → ℤ) s 0 _ _ _ _ _ (fun _ => Or.inr rfl)]
    rwa [liouvilleInProof_9 K a.F (Function.update z l 0) s 0 _ _ _ _ _ hcondImpl] at hFrameGeDep
  have ts₁ := liouvilleInProof_20 a hN shape K.k 2 z s 0 (h 0) c (V.subMembership s 0 b) (2 * K.erImpl 4) hkInProof hInlIdentity_28 hFinrankIdentityGeDep hSubMembershipEqBy
  have ts₂ := liouvilleInProof_20 a hN shape K.k 2 0 s 0 (h s₀) (c - (⌈g * K.sig⌉₊ : ℤ) * (K.k : ℤ)) (V.subMembership s 0 (b - g))
    (5 * K.erImpl 4) hkInProof hInlIdentity_28 (rk.mono _ _ _ _ _ _ _ _ _ hDepEqBy_2 hMulEqBy_21 (by norm_num) le_rfl) hSigEqBy
  rw [hSigIdentity] at ts₂
  have hadm0 : a.IntegralIdentityLogCondition 0 := fun l' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hShapeIdentity_2 := ((liouvilleInProof_7 a hN shape V).2 ⟨z, s, 0, b⟩ ⟨hz, hInlIdentity_28⟩).1
  have hShapeIdentity := ((liouvilleInProof_7 a hN shape V).2 ⟨0, s, 0, b - g⟩ ⟨hadm0, hInlIdentity_28⟩).1
  have dA := (liouvilleInProof_8 a hN shape).2 _ _ (a.specialisesElim z s 0 (V.subMembership s 0 b)) _ _ _ _ hShapeIdentity_2 ts₁ hPowEqBy_38.1
  have dBImpl := (liouvilleInProof_8 a hN shape).2 _ _ (a.specialisesElim 0 s 0 (V.subMembership s 0 (b - g))) _ _ _ _ ts₂ hShapeIdentity hPowEqBy_38.2
  have hM0Impl := (e1 A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
    ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (Nat.cast_nonneg _)).1
  have hmid : BoundCondition.logRel A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
      ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ 5 * K.erImpl 5 * K.J := by
    have hprodImpl : K.erImpl 4 * K.erImpl 5 = K.erImpl 9 * K.lam := by
      rw [RealDepData.LamLowDepData.mulEqLam]
    have hKBound_5 : K.J ≤ K.k * K.erImpl 9 * K.lam * K.J := by
      have h₁ : (1 : ℝ) ≤ K.k := by exact_mod_cast hkInProof
      have h₂ : (1 : ℝ) ≤ K.k * K.erImpl 9 * K.lam :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₁ (hN.oneBound_7 (by norm_num)))
          hN.lamBound_3
      exact le_mul_of_one_le_left hN.valuePos_3.le h₂
    have relIndexInProof_2 : (K.k : ℝ) * (K.erImpl 60 * K.lam * K.J) ≤ K.k * (K.erImpl 9 * K.lam * K.J) := by
      have h₁ := hN.powLePowOfLeOneInvPosLe (i := 9) (j := 60) (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hN.lamStrictBound.le) hN.valuePos_3.le
      exact mul_le_mul_of_nonneg_left h₂ hValueEqZero_15.le
    have hValueEqZero_19 := mul_le_mul_of_nonneg_left hD hValueEqZero_15.le
    have hL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₁ hValueEqZero_15.le) hM0Impl
    push_cast at hAlgebraMapLeT
    have key : (K.k : ℝ) * K.erImpl 4 * BoundCondition.logRel A u (⌈g * K.sig⌉₊ : ℝ) ((h 0).step c)
        ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) ≤ (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) := by
      have e : (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) = 5 * (K.k * K.erImpl 9 * K.lam * K.J) := by
        rw [show (K.k : ℝ) * K.erImpl 4 * (5 * K.erImpl 5 * K.J) = 5 * (K.k * (K.erImpl 4 * K.erImpl 5) * K.J) by ring, hprodImpl]
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left key (mul_pos hValueEqZero_15 (hN.valuePos_4 4))
  have hmono := (powBoundInProof_10 A d a.q _ _ ts₁.1 ts₂.1).1 u (g * K.sig) _ hConstantCoeffEqZero hG₁
  have hsigImpl : K.sig ≤ K.lam := by linarith [hN.lamLeSig.2, hN.lamStrictBound]
  have hMvPolynomialIdentity_23 : g * K.sig ≤ K.Q * K.lam := mul_le_mul hgQImpl hsigImpl hN.sigPosInProof.le hN.starPos.le
  have hw : (1 : ℝ) / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundInProof_20 (x := 1) zero_le_one (i := 4) (j := 32) (by norm_num)
    linarith
  have hw' : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 / 100 := by
    have := hN.powBoundInProof_20 (x := 1) zero_le_one (i := 4) (j := 60) (by norm_num)
    linarith
  have hAlgebraMapNeZero := hN.lamStrictBound.ne'
  have hq4 := (hN.powStrictBound_2 4).ne'
  have hq3 := (hN.powStrictBound_2 3).ne'
  have hr₁ : 2 * (2 * K.erImpl 4) / K.lam = 4 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp
    ring
  have hr₂ : 2 * (5 * K.erImpl 4) / K.lam = 10 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [RealDepData.LamLowDepData.lamIdentity_4]
    field_simp
    ring
  have hd : RealValuedLattice.rankDistance (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RealValuedLattice.rankDistance ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    rw [hr₁] at dA
    rw [hr₂] at dBImpl
    refine (add_le_add dA dBImpl).trans ?_
    have hw0 : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 4 := by positivity
    linarith
  have hd₁ : RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) ≤ RealValuedLattice.rankDistance (V.val ⟨z, s, 0, b⟩) ((h 0).step c) := by
    rw [RealValuedLattice.relIdentity_2]
    linarith [RealValuedLattice.relNonneg ((h 0).step c) (V.val ⟨z, s, 0, b⟩)]
  have hd₂ : RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ RealValuedLattice.rankDistance ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) := by
    rw [RealValuedLattice.relIdentity_2]
    linarith [RealValuedLattice.relNonneg (V.val ⟨0, s, 0, b - g⟩) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k))]
  have hrel : RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) ≤ 30 * (1 / (K.Q : ℝ) ^ 4) := by
    linarith
  have hrel0 : 0 ≤ RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩) :=
    add_nonneg (RealValuedLattice.relNonneg _ _) (RealValuedLattice.relNonneg _ _)
  have shrinkInProof : Real.log u * (g * K.sig) * (RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) ≤
      90 * K.erImpl 3 * K.J := by
    have h₁ : Real.log u * (g * K.sig) ≤ 3 * K.J * (K.Q * K.lam) :=
      mul_le_mul logNumberField_4 hMvPolynomialIdentity_23 hConstantCoeffEqZero (by linarith [hN.valuePos_3])
    have h₂ := mul_le_mul h₁ hrel hrel0
      (by have := hN.valuePos_3; have := hN.starPos; have := hN.lamStrictBound; positivity)
    have e : 3 * K.J * (K.Q * K.lam) * (30 * (1 / (K.Q : ℝ) ^ 4)) = 90 * K.erImpl 3 * K.J := by
      rw [RealDepData.LamLowDepData.lamIdentity_4]
      field_simp
      ring
    linarith
  have hfin : 90 * K.erImpl 3 * K.J + 5 * K.erImpl 5 * K.J ≤ 3 * K.erImpl 2 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 2) (j := 3) (by norm_num)) hN.valuePos_3.le
    have h₂ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 2) (j := 5) (by norm_num)) hN.valuePos_3.le
    have h₃ := mul_pos (hN.valuePos_4 2) hN.valuePos_3
    linarith
  calc BoundCondition.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩)
      ≤ BoundCondition.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + BoundCondition.logRel A u (g * K.sig) ((h 0).step c) (V.val ⟨0, s, 0, b - g⟩) :=
        e2 A u (g * K.sig) _ _ _ hConstantCoeffEqZero
    _ ≤ BoundCondition.logRel A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (BoundCondition.logRel A u (g * K.sig) ((h 0).step c) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) + BoundCondition.logRel A u (g * K.sig) ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add le_rfl (e2 A u (g * K.sig) _ _ _ hConstantCoeffEqZero)
    _ ≤ Real.log u * (g * K.sig) * RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) +
        (5 * K.erImpl 5 * K.J + Real.log u * (g * K.sig) * RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) :=
        add_le_add (e1 A u (g * K.sig) _ _ hConstantCoeffEqZero).2
          (add_le_add (hmono.trans hmid) (e1 A u (g * K.sig) _ _ hConstantCoeffEqZero).2)
    _ = Real.log u * (g * K.sig) * (RealValuedLattice.rel (V.val ⟨z, s, 0, b⟩) ((h 0).step c) + RealValuedLattice.rel ((h s₀).step ((c : ℝ) - ⌈g * K.sig⌉₊ * K.k)) (V.val ⟨0, s, 0, b - g⟩)) +
        5 * K.erImpl 5 * K.J := by ring
    _ ≤ 90 * K.erImpl 3 * K.J + 5 * K.erImpl 5 * K.J := by linarith
    _ ≤ 3 * K.erImpl 2 * K.J := hfin

end Arithmetic.E.RuleSystemTransfer
