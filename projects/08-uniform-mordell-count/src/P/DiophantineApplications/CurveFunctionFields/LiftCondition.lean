module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
import P.DiophantineApplications.CurveFunctionFields.RangeNatDegree
import P.DiophantineApplications.CurveFunctionFields.HprimEval2
import P.DiophantineApplications.CurveFunctionFields.HprimResultant
import P.DiophantineApplications.CurveFunctionFields.NumberFieldFinrank

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open Arithmetic.CurveFunctionFields Arithmetic.CurveFunctionFields.TopologicalSpaceSpaceCondition_3 in
private theorem genusLePow_2 {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : IsCurveFunctionField F K) (hM : Corollaries.Curves.IsModel G t y)
    (hdegImpl : DegreeLe G n) : functionFieldGenus F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finiteDimensionalGtCoord hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : IntermediateFieldTrdegClosedTrdeg F K := coeInsertCoeSingleton hC hM
  have ht0Impl : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have hInjectiveIdentity_19 := transcendental_iff_injective.1 ht
  have hG0Impl : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hLeadingCoeffNeLeadingCoeffNeZero : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hG0Impl
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have hAevalNeMapZero_3 : aeval t G.leadingCoeff ≠ 0 := fun h ↦ hLeadingCoeffNeLeadingCoeffNeZero (hInjectiveIdentity_19 (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := isIntegralAdjoin_31 ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    intermediateFieldEqTop_23 (hmem _) hAevalNeMapZero_3 (intermediateFieldEqTop_20 hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have hValueNonneg : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have hMinpolyEqNatDegree_2 : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, hlt1, hlt⟩ := univLeAdd hK ht
  have hFiniteDimensionalEqBy : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, δ ^ 2 * lt w ∈ valuationSubringInProof_23 F K t :=
    fun w hw O hO hOMembership_3 ↦ aevalMemO_3 ht hzint hgen lt hlt1 hw hO hOMembership_3
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨lieSubalgebraLieSpan, hLam_19, -⟩ := univLeAdd hK hu
  have hDt : lieSubalgebraLieSpan (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ ht0Impl, Derivation.map_one_eq_zero]
    have h1 := congrArg lieSubalgebraLieSpan h0
    rw [map_zero, map_add, map_smul, map_smul, hLam_19, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * lieSubalgebraLieSpan (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc lieSubalgebraLieSpan (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * lieSubalgebraLieSpan (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, lieSubalgebraLieSpan w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, hDt, smul_eq_mul, mul_comm]
  have hgen0 : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    ht0Impl (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have hcKImpl : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hgen0)
  set θ := c • z with hθ
  have hMulIdentity_20 : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← hcKImpl]; rfl
  have hintInProof : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := isIntegralAdjoin_31 hu (rangeNatDegree_12 n G)
      (by rw [evalIdentity_277 ht0Impl hdegImpl.2, hM.root, zero_div])
    rw [leadingCoeffEqReflect hG0Impl,
      aevalIdentity_81 (p := G.leadingCoeff) ht0Impl (hdegImpl.2 G.natDegree)] at h
    rw [hMulIdentity_20, hz]
    convert h using 1
    field_simp
  have hIntermediateFieldEqTop_13 : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [hMulIdentity_20]
    exact intermediateFieldEqTop_23 (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ ht0Impl)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with hLe_2
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := aevalEqNatDegree_2 (minpoly F⟮t⟯ z) c z
    rw [← h1, hMinpolyEqNatDegree_2] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [hcKImpl] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ ht0Impl
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ valuationSubringInProof_26 F K t := by
    intro w hw O hO hOMembership_3
    have hMemOrInvMemIdentity : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left hOMembership_3
    have h := aevalMemO_5 hu heq hintInProof hIntermediateFieldEqTop_13 lieSubalgebraLieSpan hLam_19 hw hO hMemOrInvMemIdentity
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := hdegImpl.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have hpowImpl : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [hpowImpl]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * lieSubalgebraLieSpan w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem hMemOrInvMemIdentity j))
  obtain ⟨m₁, e, he1, he2Impl, hExpIdentity_2⟩ := finiteDimensionalCharZero F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, hf3Impl⟩ := toAlgebraOfAlgebraMapEq_2 F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 he2Impl.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, hred⟩ := uniformPointsMatrix algebraMapRatFunc_2 F K hK t ht m₂ e f he1 he2Impl hExpIdentity_2 hf1 hf2 hf3Impl
  obtain ⟨ω', d', l₀, hnb⟩ := transferInProof_2 closedIsIntegral F K hK t ht m₂ ω d hred
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have hToNatIdentity : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, hToNatIdentity]
  have hcoord : ∀ x ∈ valuationSubringInProof_23 F K t, x * (t ^ M)⁻¹ ∈ valuationSubringInProof_26 F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', hb0Impl, hab, hLogEqBy_8⟩ := (hnb.inf _).1 hx'
    have hPowEqPolynomial_2 : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [hPowEqPolynomial_2] at hLogEqBy_8
    have hrepr : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hToNatIdentity]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [hLogEqBy_8]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, hToNatIdentity]
        ring
      rw [e1, e2]
    have hcoImpl := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at hcoImpl
    rw [hcoe, hcoe, hcoe, hToNatIdentity] at hcoImpl
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ hb0Impl l (hInjectiveIdentity_19 (h.trans (map_zero _).symm))
    have aevalEqEvalEval : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply hInjectiveIdentity_19
      simp only [map_mul, map_pow, aeval_X]
      field_simp at hcoImpl
      linear_combination hcoImpl
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), hrepr.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at aevalEqEvalEval
      exact mul_ne_zero (mul_ne_zero hp0 (hb0Impl l)) (pow_ne_zero _ X_ne_zero) aevalEqEvalEval
    have h1 := congrArg natDegree aevalEqEvalEval
    rw [natDegree_mul (mul_ne_zero hp0 (hb0Impl l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (hb0Impl l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have hFinrankEqBy_10 : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ hValueNonneg), zero_smul]
  have hrange : ∀ w ∈ Corollaries.Curves.regularDifferentials F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using hcoord _ (hFiniteDimensionalEqBy w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : Corollaries.Curves.regularDifferentials F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc Corollaries.Curves.functionFieldGenus F K = Module.finrank F (Corollaries.Curves.regularDifferentials F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := hFinrankEqBy_10
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact hdegImpl.1

private theorem powBoundInProof_503 (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem addLeFactorial {G G' : ℕ → ℕ} (hL : Arithmetic.V.EffectiveForm.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have hidImpl : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := powBoundInProof_503 n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le hidImpl 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem liftCondition_132 : LiftCondition_62 := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨hsingImpl, hgen⟩ := addLeFactorial hL n
  refine ⟨fun hP => ?_, (genusLePow_2 hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (pointsImpl k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (Arithmetic.CurveFunctionFields.ArithmeticCondition_79.evalEvalLePoints
            Arithmetic.CurveFunctionFields.hprimEval hC hM hP)
          (by push_cast; exact Arithmetic.CurveFunctionFields.hprimResultant k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 hsingImpl)

end Corollaries.Curves
