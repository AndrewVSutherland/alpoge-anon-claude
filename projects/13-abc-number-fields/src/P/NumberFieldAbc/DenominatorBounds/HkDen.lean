import P.NumberFieldAbc.DenominatorBounds.ArithmeticAllDegreesFormCondition
import P.NumberFieldAbc.DenominatorBounds.ArithmeticVariantsCondition
import P.NumberFieldAbc.DenominatorBounds.WittVector

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps
open NumberField Module

private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof F := by
  unfold cfInProof
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem valueNonnegUnfold : NumberFieldLogFinrankCondition := by
  intro F _ _
  have hd := oneLeLog_9 F
  have hD : 1 ≤ 1 + cfInProof F := by linarith [valueNonneg_11 F]
  refine ⟨by simp [logFinrank, cfInProof_2], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold logFinrank
    linarith [one_le_pow₀ (n := B) hd]
  · unfold sizeMvPolynomial logFinrank
    ring
  · unfold logFinrank
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end Arithmetic.AllDegreesForm.UniformVojtaSteps

noncomputable section
namespace Arithmetic.Variants.BelowCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.IntegerPointTransfer Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory
open Arithmetic.V.DegreeOneTransfer (SubmoduleDenCondition)

namespace ArithmeticVariantsCondition_17

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem qMemDep_13 {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (ht0Impl : 0 ≤ t) {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K 1 c) : Q ∈ submoduleDep p dep K ω (t * c) := by
  rw [depIffSupport] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) ht0Impl)
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have hRangeNotMem : 0 ≤ natDegreeBound p v := by unfold natDegreeBound; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) hRangeNotMem
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem grpOverEqAeval (m : ℕ) {ι : Type} (x : Pt p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (grpOver p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (grpOver p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOverEqSuccPos, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (depEqCoeff _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem evalIdentity_54 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (wittVector_25 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← wittVectorEqCoeff_3, h, eval₂_comp_left, eval_map]
  rfl

theorem hEqCoeff {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (hmonImpl : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (hmonImpl h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem grpOverMemEval_2 (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) K (map (wittVector_25 K m) (mvPolynomialInProof_28 den num e E mon q)) ∈
      submoduleInProof_15 p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) K)
        (mvPolynomialInProof_28 den num e E mon i)) := by
  have h := grpOverMemEval (p := p) (K := K) m k hk (mvPolynomialInProof_28 den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem toRingHomEqEval (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → ArithmeticCarrier_2 α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ => n) K)
          (mvPolynomialInProof_28 den num e E mon (.inl l)) := by
  simp only [rel, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      wittVectorEqEval,
    wittVectorEqAevalIdentity_3, mvPolynomialInProof_28, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end ArithmeticVariantsCondition_17

open ArithmeticVariantsCondition_17 in
set_option maxHeartbeats 1000000 in
theorem hkDen : ArithmeticVariantsCondition_17 := by
  intro hGGIndepHspanHsize N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden hmonImpl
      hsurj inlInProof_57 hValuationEqLeMaxRight hsmImpl
    hkill hValueNonneg_24 hSubMemIdeal_2 vecMulVecInProof x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, overInProof_24, -⟩ := hGGIndepHspanHsize p (ResidueGeometry.PrimeFieldClosure p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have extInProof_4 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have primesInProof_23 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hAddEqMulLeMul : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have hkS : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have hnatImpl : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have hk1Impl : 1 ≤ k' := by nlinarith
  have hkkImpl : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have hAddIdentity_106 : a + k ≤ c₀ := by omega
  have hMulEqBy_62 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have ht0Impl : 0 ≤ t := (inlInProof_57 (.inl (.inl u))).trans (hValuationEqLeMaxRight (.inl u))
  have hHkIdentity : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast hnatImpl
  push_cast at hHkIdentity
  have hAddIdentity_100 : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have hMon_3 : (k : ℝ) ≤ k' := by exact_mod_cast hkkImpl
  have hAddIdentity_180 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast hAddIdentity_106
  have hMulIdentity_142 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast hMulEqBy_62
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hG0Impl : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hSubtypeDistinct : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold SubmoduleDenCondition at hkill
  obtain ⟨𝒳, formHkill, depInProof_149, hloc, h, listHeightLog, hhom, htop⟩ := hkill
  set r : Pt p (β ⊕ Unit ⊕ μ × μ) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier_2 α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p))
      (mvPolynomialInProof_28 den num e E mon i) with hr
  set U : ℕ → Unit → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1) := fun j _ =>
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
            (X (inrInl_5 (β := β) (μ := μ) u j)) ^
      arithmeticAllDegreesForm_11 a G j with hU
  set subringInProof_13 := submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k' r with hLogBound
  set Z := fun j => null p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k' r τ γ U j with hZImpl
  have hx' : ∀ Q ∈ Z 3, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1) x Q = 0 := hx
  set mvPolynomialBound_3 := fun l : ArithmeticCarrier_2 α β μ => grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
      (X l) with hPowEqLtTwoPowSelf
  set IsIntegralIsIntegralAlgebraMap := grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
    (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (ResidueGeometry.PrimeFieldClosure p) m) den)) with hDb
  set CoeffWeightedHomogeneousComponent := grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithmeticCarrier_2 α β μ)) h) with boundedDegree_138
  set P := pull p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (Sum.inl : α ⊕ β → ArithmeticCarrier_2 α β μ) with hP
  have hMvPolynomialIdentity_40 := overInProof_24 (Sum.inl : α ⊕ β → ArithmeticCarrier_2 α β μ) Sum.inl_injective
  have hR1 : mvPolynomialBound_3 (.inr (.inl 1)) - (1 + mvPolynomialBound_3 (.inr (.inl 0)) * IsIntegralIsIntegralAlgebraMap ^ E) ∈ subringInProof_13 := by
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Impl (.inr (.inl ()))
    simp only [mvPolynomialInProof_28, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have hR3 : ∀ b j, mvPolynomialBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolynomialBound_3 (.inr (.inr (.inl b))) *
      grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithmeticCarrier_2 α β μ))
            (monomial (mon j) (1 : ResidueGeometry.PrimeFieldClosure p))) +
      mvPolynomialBound_3 (.inr (.inl 2)) * mvPolynomialBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringInProof_13 := by
    intro b j
    have h1 := grpOverMemEval_2 den num e E mon m k' hk1Impl (.inr (.inr (b, j)))
    simp only [mvPolynomialInProof_28, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have hPMemSubmoduleDep : ∀ (ω : ArithmeticCarrier_2 α β μ → ℝ) c A,
      A ∈ submoduleDep p (fun _ : α ⊕ β => m + 1) (ResidueGeometry.PrimeFieldClosure p) (ω ∘ Sum.inl) c →
      P A ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) ω c :=
          fun ω c A hA => hMvPolynomialIdentity_40.1 ω c A hA
  have hP1 : ∀ c A, A ∈ submoduleDep p (fun _ : α ⊕ β => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 c →
      P A ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 c :=
          fun c A hA => hMvPolynomialIdentity_40.1 1 c A hA
  have hMvPolynomialSubfield : ∀ f : MvPolynomial (α ⊕ β) (ResidueGeometry.PrimeFieldClosure p),
      P (grpOver p _ (ResidueGeometry.PrimeFieldClosure p) f) = grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (rename Sum.inl f) := hMvPolynomialIdentity_40.2.2.2.1
  have hSubfieldIdentity_7 : (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k (rel p (ResidueGeometry.PrimeFieldClosure p) (m + 1) den num)).map
      P.toLinearMap ≤ subringInProof_13 :=
    (Submodule.map_mono (unfoldSubmoduleLe hkkImpl _)).trans
        (hMvPolynomialIdentity_40.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [toRingHomEqEval den num e E mon (m + 1) l])
  have hMvPolynomialIdentity_4 : ∀ (M : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * submoduleDep p (fun _ : α ⊕ β => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 c →
        P A ∈ M.map P.toLinearMap * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1)
            (ResidueGeometry.PrimeFieldClosure p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have hDenIdentity_6 : P (aevalIdentityInl p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) den) = IsIntegralIsIntegralAlgebraMap := by
    rw [denGrpOver, hMvPolynomialSubfield, rename_rename]
  have hAsIdealIff : P (aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u) = mvPolynomialBound_3 (.inl (.inl u)) := by
    rw [grpOverInl, hMvPolynomialSubfield, rename_X]
  have houseInProof_7 : P (grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (rename (fun s => Sum.inl (e s)) h)) = CoeffWeightedHomogeneousComponent := by
    rw [hMvPolynomialSubfield, rename_rename]
    rfl
  have hX1 : ∀ l, mvPolynomialBound_3 l ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 := fun l => by
    simpa using depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) m (1 : ArithmeticCarrier_2 α β μ → ℝ) l
        (by norm_num)
  have hArithmeticCarrier : ∀ l, mvPolynomialBound_3 l ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) τ (τ l) :=
    fun l => depMembership_4 m τ l (inlInProof_57 l)
  have hSubfieldIdentity_4 : (rename (Sum.inl ∘ Sum.inl : α → ArithmeticCarrier_2 α β μ)
      (map (wittVector_25 (ResidueGeometry.PrimeFieldClosure p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((mvPolynomialLeTotalDegree _ den).trans hden)
  have hSubmoduleDepIdentity_5 : IsIntegralIsIntegralAlgebraMap ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 N := by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast hSubfieldIdentity_4
  have hSubmoduleDepIdentity_4 : IsIntegralIsIntegralAlgebraMap ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) τ (t * N) := by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m _ τ t ht0Impl fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hSubfieldIdentity_4) ht0Impl
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact hValuationEqLeMaxRight _
  have hSubmoduleDepIdentity_6 : CoeffWeightedHomogeneousComponent ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 κ := by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have hSubfieldEqBy_4 : aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ∈ submoduleDep p (fun _ : α ⊕ β => m + 1)
      (ResidueGeometry.PrimeFieldClosure p) 1 1 := by
    rw [grpOverInl]
    simpa using depMembership_4 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have hU0Impl : ∀ f, U 0 f = mvPolynomialBound_3 (.inr (.inl 1)) := fun _ => pow_one _
  have extInProof : ∀ f, U 1 f = mvPolynomialBound_3 (.inl (.inl u)) ^ a := fun _ => rfl
  have hU2Impl : ∀ f, U 2 f = mvPolynomialBound_3 (.inr (.inl 2)) ^ G := fun _ => rfl
  have hXMemBound : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, hMon_4⟩ := hloc Q hQ
    have hHahnSeriesIdentity : Q - aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B ∈
        submoduleDep p (fun _ : α ⊕ β => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (a + k) :=
      sub_mem (depBound_5 (by linarith) (formHkill hQ))
        (depBound_5 (le_of_eq (by ring)) (mulMemDep (powMemDep hSubfieldEqBy_4 a) hB))
    have hPY : P (Q - aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) =
        P Q - mvPolynomialBound_3 (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, hAsIdealIff]
    have hMulMemDep : IsIntegralIsIntegralAlgebraMap ^ E * P (Q - aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) ∈
        subringInProof_13 * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
      have h1 := hMvPolynomialIdentity_4 _ k _ hMon_4
      rw [map_mul, map_pow, hDenIdentity_6] at h1
      exact mul_le_mul' hSubfieldIdentity_7 le_rfl h1
    have algebraMapInProof_154 : P (Q - aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine xMemArithmetic (j := 0) (depBound_5 (by linarith) (hP1 _ _ hHahnSeriesIdentity)) ?_ fun f => ?_
      · have h1 := hPMemSubmoduleDep τ _ _ (qMemDep_13 (ω := τ ∘ Sum.inl) (fun l => hValuationEqLeMaxRight l) ht0Impl hHahnSeriesIdentity)
        refine depBound_5 ?_ h1
        nlinarith
      · rw [hU0Impl f]
        exact xMemMul le_sup_left le_rfl
            (yMemSubmodule_3 (N := subringInProof_13) le_rfl (k := 0)
          (xMemDep_2 le_rfl hR1) (hX1 _) (hP1 _ _ hHahnSeriesIdentity) hMulMemDep (by linarith) (by linarith)
              (by linarith))
    refine xMemArithmetic (j := 1) (depBound_5 hMon_3 (hP1 _ _ (formHkill hQ)))
      (depBound_5 hSubMemIdeal_2 (hPMemSubmoduleDep τ _ _ (depInProof_149 hQ))) fun f => ?_
    rw [extInProof f, show P Q = mvPolynomialBound_3 (.inl (.inl u)) ^ a * P B + P
        (Q - aevalIdentityInl_2 p (ResidueGeometry.PrimeFieldClosure p) (m + 1) (β := β) u ^ a * B)
      by rw [hPY]; ring]
    refine add_mem ?_ (xMemDep_2 (by linarith) (Submodule.mem_sup_right algebraMapInProof_154))
    exact xMemMul (le_sup_left.trans le_sup_left) (depBound_5 hMon_3)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => hXMemBound Q hQ
  have htop' : IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogeneousComponent ^ a' ∈ (Z 2 ⊔ subringInProof_13) * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1)
      (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    have h1 := hMvPolynomialIdentity_4 _ k _ htop
    rw [map_mul, map_pow, map_pow, hDenIdentity_6, houseInProof_7, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV hSubfieldIdentity_7) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have hGrpOverIdentity_7 : CoeffWeightedHomogeneousComponent = ∑ j, α' j • grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithmeticCarrier_2 α β μ))
          (monomial (mon j) (1 : ResidueGeometry.PrimeFieldClosure p))) := by
    have h1 := congrArg (fun F => grpOver p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : ArithmeticCarrier_2 α β μ)) F))
          (hEqCoeff mon hmonImpl hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have hInrMembership : ∀ (b : μ) (flag : Bool), ∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, flag)))) ∈
      submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have hCardBound_13 : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, true)))) - (mvPolynomialBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolynomialBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, false))))) ∈ subringInProof_13 := by
      rw [hGrpOverIdentity_7, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (hR3 b j)
    have hx2 : mvPolynomialBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1)
        (ResidueGeometry.PrimeFieldClosure p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulMemDep (hX1 _) hSubmoduleDepIdentity_6)
    have hz2 : mvPolynomialBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, false)))) ∈
        submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ => m + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (κ + 2) :=
      depBound_5 (by linarith) (mulMemDep (hX1 _) (hInrMembership b false))
    have hdiff := powMemDep_3 (M := subringInProof_13) (by linarith)
        (depBound_5 (by linarith) (hInrMembership b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine xMemArithmetic (j := 2) ?_ ?_ fun f => ?_
    · refine depBound_5 ?_ (mulMemDep (powMemDep hSubmoduleDepIdentity_5 E) (powMemDep (hInrMembership b true) (a' + G)))
      push_cast
      nlinarith
    · refine depBound_5 ?_ (mulMemDep (powMemDep hSubmoduleDepIdentity_4 E) (powMemDep (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (depBound_5 (hsmImpl b j) (hArithmeticCarrier _))) (a' + G)))
      push_cast
      nlinarith
    rw [hU2Impl f, show IsIntegralIsIntegralAlgebraMap ^ E * (∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (mvPolynomialBound_3
          (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolynomialBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolynomialBound_3
                 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * IsIntegralIsIntegralAlgebraMap ^ E +
      IsIntegralIsIntegralAlgebraMap ^ E * (mvPolynomialBound_3 (.inr (.inr (.inl b))) * CoeffWeightedHomogeneousComponent +
        mvPolynomialBound_3 (.inr (.inl 2)) * ∑ j, α' j • mvPolynomialBound_3 (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (xMemDep (le_sup_right.trans le_sup_left) ?_
        (mulMemDep_2 hdiff (powMemDep hSubmoduleDepIdentity_5 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hinImpl : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1))) =
        (a' + G).choose i • (IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1),
          IsIntegralIsIntegralAlgebraMap ^ E * ((y * CoeffWeightedHomogeneousComponent) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (IsIntegralIsIntegralAlgebraMap ^ E * CoeffWeightedHomogeneousComponent ^ a') * (y ^ (a' + j) * CoeffWeightedHomogeneousComponent ^ j * z ^ (a' + G - (a' + j))) from fun y
                 z => by ring]
      refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mulMemDep_2 htop' (mulMemDep (mulMemDep (powMemDep (hX1 _) _) (powMemDep hSubmoduleDepIdentity_6 j))
            (powMemDep hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub hinImpl]
        push_cast
        ring
      rw [hc]
      push_cast
      have hMemFilterIdentity_4 : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1),
        IsIntegralIsIntegralAlgebraMap ^ E * (y ^ i * (mvPolynomialBound_3 (.inr (.inl 2)) * z) ^ (G + q)) =
          mvPolynomialBound_3 (.inr (.inl 2)) ^ G * (IsIntegralIsIntegralAlgebraMap ^ E * y ^ i * z ^ G * (mvPolynomialBound_3 (.inr (.inl 2)) * z) ^ q) from
                   fun y z => by ring]
      refine xMemMul (le_sup_left.trans le_sup_left) (depBound_5 ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mulMemDep (mulMemDep (mulMemDep (powMemDep hSubmoduleDepIdentity_5 E) (powMemDep hx2 i)) (powMemDep (hInrMembership b false) G))
              (powMemDep hz2 q)))
      have hPowEqLeMulOfPosRight : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have hPowerSeriesIdentity_6 : ∀ l, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_2 α β μ => m + 1) x (mvPolynomialBound_3 l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [hPowEqLtTwoPowSelf, grpOverEqAeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have hden0Impl : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have hdet0 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have hdetImpl : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [hdetImpl]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply listHeightLog
    rw [hEqCoeff mon hmonImpl hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra hallImpl
    push Not at hallImpl
    have hMatrixIdentity_13 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallImpl b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have isIntegralInProof_184 := RingHom.map_det (iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, isIntegralInProof_184]
      exact hMatrixIdentity_13
    exact hdet0 ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := mulLeAdd
  have logHeightLeFinrank := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at logHeightLeFinrank
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) logHeightLeFinrank
  · rw [hDb, grpOverEqAeval, eval_rename]
    have h2 := pow_ne_zero (p ^ m) hden0Impl
    rw [evalIdentity_54] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, hPowerSeriesIdentity_6]
    exact hb

end Arithmetic.Variants.BelowCondition

end
