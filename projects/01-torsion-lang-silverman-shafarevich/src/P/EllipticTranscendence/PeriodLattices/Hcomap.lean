import Mathlib
import P.EllipticTranscendence.PeriodLattices.IsCMConditionCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C

namespace MaxSynthPendingDepthAddLeftCancelTheory

theorem existsUnfoldIfPos (hJImpl : JInvariantUnlikelyIntersections.J.IsCMCondition_3) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsCMCondition_5 x i k) :
    ∃ N : ℕ, ValuationSubmonoidCondition N x i k := by
  unfold IsCMCondition_5 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN, hm⟩ := (hJImpl _).1 h
    exact ⟨N, hm, fun _ => hN⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, hN, fun h' => (hik h').elim⟩

theorem ballInclusionInProof_9 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    (p : Ideal (MvPolynomial (Fin n) K)) (i k i' k' : Fin n) {X Y : ℝ} (h : X ≤ Y) :
    ballInProof_6 p i k i' k' X ⊆ ballInProof_6 p i k i' k' Y := by
  rintro x ⟨hx, N, N', h1, h2, r1, r2⟩
  exact ⟨hx, N, N', h1.trans h, h2.trans h, r1, r2⟩

theorem toRingHomMem (hG : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) {L : Type} [Field L] [Algebra L ℂ] {K : Type} [Field K]
    [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvPolynomialAeval_3 p, (fun a => σ (x a)) ∈ mvPolynomialAeval_3 p) (σ : ℂ →ₐ[L] ℂ) {X : ℝ}
    {x : Fin n → ℂ} (hx : x ∈ ballInProof_6 p i k i' k' X) :
    (fun a => σ (x a)) ∈ ballInProof_6 p i k i' k' X := by
  obtain ⟨hV, N, N', h1, h2, r1, r2⟩ := hx
  exact ⟨hσ σ x hV, N, N', h1, h2, ⟨hG σ.toRingHom N _ _ r1.1, r1.2⟩,
    ⟨hG σ.toRingHom N' _ _ r2.1, r2.2⟩⟩

theorem isAlgebraicInProof_112 (hcomapImpl : MvPolynomialAlgebraicNumbers) (hG : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) {L : Type} [Field L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvPolynomialAeval_3 p, (fun a => σ (x a)) ∈ mvPolynomialAeval_3 p) {X : ℝ}
    (hfin : (ballInProof_6 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ ballInProof_6 p i k i' k' X)
    (a : Fin n) : IsAlgebraic L (x a) := by
  by_contra htrImpl
  choose σ hAdjoinRootIdentity using fun m : ℤ => hcomapImpl L (x a) htrImpl m
  refine (Set.infinite_of_injective_forall_mem (f := fun m : ℤ => fun b => σ m (x b)) ?_
    (fun m => toRingHomMem hG hσ (σ m) hx)) hfin
  intro m m' h
  have h1 := congrFun h a
  simp only [hAdjoinRootIdentity] at h1
  exact_mod_cast add_left_cancel h1

theorem finrankLeNcard (hG0Impl : EvalEvalCondition) (hG : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {K : Type}
    [Field K] [Algebra K ℂ] {n : ℕ} {p : Ideal (MvPolynomial (Fin n) K)} {i k i' k' : Fin n}
    (hσ : ∀ σ : ℂ →ₐ[L] ℂ, ∀ x ∈ mvPolynomialAeval_3 p, (fun a => σ (x a)) ∈ mvPolynomialAeval_3 p) {X : ℝ}
    (hfin : (ballInProof_6 p i k i' k' X).Finite) {x : Fin n → ℂ} (hx : x ∈ ballInProof_6 p i k i' k' X)
    [FiniteDimensional L (IntermediateField.adjoin L (Set.range x))] :
    Module.finrank L (IntermediateField.adjoin L (Set.range x)) ≤
      (ballInProof_6 p i k i' k' X).ncard := by
  set F := IntermediateField.adjoin L (Set.range x) with hF
  haveI : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  haveI := hfin.to_subtype
  have hmem : ∀ a, x a ∈ F := fun a => IntermediateField.subset_adjoin L _ ⟨a, rfl⟩
  let φ : (F →ₐ[L] ℂ) → ballInProof_6 p i k i' k' X := fun ι => ⟨fun a => ι ⟨x a, hmem a⟩, by
      obtain ⟨σ, hAlgebraMapIdentity_90⟩ := hG0Impl.1 L F F.val ι
      have he : (fun a => ι ⟨x a, hmem a⟩) = fun a => σ (x a) := by
        funext a
        rw [← hAlgebraMapIdentity_90]
        rfl
      rw [he]
      exact toRingHomMem hG hσ σ hx⟩
  have hinj : Function.Injective φ := by
    intro ι ι' h
    apply IntermediateField.adjoin_algHom_ext
    rintro y ⟨a, rfl⟩
    exact congrFun (congrArg Subtype.val h) a
  rw [← AlgHom.card L F ℂ, Fintype.card_eq_nat_card, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective φ hinj

set_option synthInstance.maxHeartbeats 200000 in
theorem finrankPos {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (F : IntermediateField K0 ℂ) [FiniteDimensional K0 F] (y : ℂ) (hy : y ∈ F) :
    IsAlgebraic E y ∧ (minpoly E y).natDegree ≤ Module.finrank E K0 * Module.finrank K0 F := by
  haveI : IsScalarTower E F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional E F := Module.Finite.trans K0 F
  have h1 : (minpoly E (⟨y, hy⟩ : F)).natDegree ≤ Module.finrank E F := minpoly.natDegree_le _
  have h2 : minpoly E (⟨y, hy⟩ : F) = minpoly E y :=
    (minpoly.algebraMap_eq (algebraMap F ℂ).injective _).symm
  rw [Module.finrank_mul_finrank E K0 F]
  refine ⟨?_, h2 ▸ h1⟩
  have hi : IsIntegral E (⟨y, hy⟩ : F) := IsIntegral.of_finite E _
  exact (hi.map (IsScalarTower.toAlgHom E F ℂ)).isAlgebraic

theorem relLeLab {r : ℕ} {t : Fin r → ℂ} {c κ : ℝ} {m : ℕ}
    (h1 : ∀ (x y : ℂ) (N : ℕ), IsAlgebraic (intermediateFieldInProof_8 t) x → IsAlgebraic (intermediateFieldInProof_8 t) y →
      (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m → (minpoly (intermediateFieldInProof_8 t) y).natDegree ≤ m →
        ¬ IsCMImpl x → DiscriminantCondition N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ))
    (h2 : ∀ x : ℂ, IsAlgebraic (intermediateFieldInProof_8 t) x → (minpoly (intermediateFieldInProof_8 t) x).natDegree ≤ m → IsCMImpl x →
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ DiscriminantCondition N x x)
    {n : ℕ} {x : Fin n → ℂ}
    (hdegImpl : ∀ a, IsAlgebraic (intermediateFieldInProof_8 t) (x a) ∧ (minpoly (intermediateFieldInProof_8 t) (x a)).natDegree ≤ m)
    {i k : Fin n} (h : IsCMCondition_5 x i k) : ∃ N : ℕ, (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ ValuationSubmonoidCondition N x i k := by
  unfold IsCMCondition_5 at h
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl] at h
    obtain ⟨N, hN2, hNle, hm⟩ := h2 _ (hdegImpl i).1 (hdegImpl i).2 h
    exact ⟨N, hNle, hm, fun _ => hN2⟩
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h.2
    exact ⟨N, h1 _ _ N (hdegImpl i).1 (hdegImpl k).1 (hdegImpl i).2 (hdegImpl k).2 h.1 hN, hN,
      fun h' => (hik h').elim⟩

theorem instConjActToConjAct {C0 c c0 κ d : ℝ} (hκ : 1 ≤ κ) (hc : 1 ≤ c) (hc0 : 1 ≤ c0) (hd : 1 ≤ d)
    (h : d ≤ C0 * (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ))) :
    d ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) ^ 2 := by
  have hValueNonneg_22 : 0 < κ := by linarith
  have e1 : (c * (c0 * d) ^ (2 * κ)) ^ (1 / (4 * κ)) =
      c ^ (1 / (4 * κ)) * (c0 ^ (1 / 2 : ℝ) * d ^ (1 / 2 : ℝ)) := by
    rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by positivity),
      show 2 * κ * (1 / (4 * κ)) = (1 / 2 : ℝ) by field_simp; ring,
      Real.mul_rpow (by linarith) (by linarith)]
  rw [e1] at h
  have hs : (d ^ (1 / 2 : ℝ)) ^ 2 = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hs0 : 0 < d ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have h' : (d ^ (1 / 2 : ℝ)) ^ 2 ≤ (C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by
    rw [hs]
    calc d ≤ _ := h
      _ = _ := by ring
  have h3 : d ^ (1 / 2 : ℝ) ≤ C0 * c ^ (1 / (4 * κ)) * c0 ^ (1 / 2 : ℝ) := by nlinarith
  rw [← hs]
  exact pow_le_pow_left₀ hs0.le h3 2

end MaxSynthPendingDepthAddLeftCancelTheory

open MaxSynthPendingDepthAddLeftCancelTheory in
theorem minpolyInProof_3 (hcomapImpl : MvPolynomialAlgebraicNumbers) (hG0Impl : EvalEvalCondition) (hG : JInvariantUnlikelyIntersections.G.CardMvPolynomialCondition_5) (hJImpl : JInvariantUnlikelyIntersections.J.IsCMCondition_3) (minpolyInProof_6 : IsAlgClosedIdealCondition)
    (hL : AlgebraicIndependentIsAlgebraic_3) (hT : IdealMvPolynomialCondition_44) : SubringPullCondition := by
  intro A B hA hU K _ _ _ n p hp hdim i k i' k' hNeInProof hNS
  obtain ⟨r, t, ht, K0, hK0, hσ⟩ := hT K n p
  obtain ⟨κ, hκ, locInProof_63⟩ := hL B
  obtain ⟨c, hc, hLc⟩ := locInProof_63 A hA hU
  have hValueNonneg_22 : 0 < κ := by linarith
  obtain ⟨C0, hC0Impl⟩ := minpolyInProof_6 K n p hp hdim i k i' k' hNeInProof hNS (1 / (4 * κ)) (by positivity)
  have hc0 : 1 ≤ Module.finrank (intermediateFieldInProof_8 t) K0 := Module.finrank_pos
  haveI : CharZero K0 := RingHom.charZero (algebraMap K0 ℂ)
  refine (hC0Impl (max 1 (c * ((Module.finrank (intermediateFieldInProof_8 t) K0 : ℝ) *
      (C0 * c ^ (1 / (4 * κ)) * (Module.finrank (intermediateFieldInProof_8 t) K0 : ℝ) ^ (1 / 2 : ℝ)) ^ 2) ^ (2 * κ)))
      (le_max_left _ _)).1.subset ?_
  rintro x ⟨hx, h1, h2⟩
  obtain ⟨N, r1⟩ := existsUnfoldIfPos hJImpl h1
  obtain ⟨N', r2⟩ := existsUnfoldIfPos hJImpl h2
  have hx0 : x ∈ ballInProof_6 p i k i' k' (max 1 (max (N : ℝ) N')) :=
    ⟨hx, N, N', (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), r1, r2⟩
  have halg : ∀ a, IsAlgebraic K0 (x a) :=
    isAlgebraicInProof_112 hcomapImpl hG hσ (hC0Impl _ (le_max_left _ _)).1 hx0
  haveI finiteDimensionalInProof_43 : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro y ⟨a, rfl⟩; exact (halg a).isIntegral)
  have hd : 1 ≤ Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) :=
    Module.finrank_pos
  have hdegImpl := fun a => finrankPos K0 (IntermediateField.adjoin K0 (Set.range x)) (x a)
    (IntermediateField.subset_adjoin K0 _ ⟨a, rfl⟩)
  obtain ⟨hL1Impl, hL2⟩ := hLc r t ht (Module.finrank (intermediateFieldInProof_8 t) K0 *
    Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)))
  obtain ⟨M, hM, s1⟩ := relLeLab hL1Impl hL2 hdegImpl h1
  obtain ⟨M', hM', s2⟩ := relLeLab hL1Impl hL2 hdegImpl h2
  set c0 := Module.finrank (intermediateFieldInProof_8 t) K0 with matroidInProof_15
  set d := Module.finrank K0 (IntermediateField.adjoin K0 (Set.range x)) with vecMulVecInProof_2
  have hcd : (1 : ℝ) ≤ ((c0 * d : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hPowIdentity_492 : 1 ≤ c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ) :=
    one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow hcd (by linarith))
  have hxd : x ∈ ballInProof_6 p i k i' k' (c * ((c0 * d : ℕ) : ℝ) ^ (2 * κ)) :=
    ⟨hx, M, M', hM, hM', s1, s2⟩
  have hcard := finrankLeNcard hG0Impl hG hσ (hC0Impl _ hPowIdentity_492).1 hxd
  have hb : (d : ℝ) ≤ C0 * (c * ((c0 : ℝ) * d) ^ (2 * κ)) ^ (1 / (4 * κ)) := by
    have h3 := (Nat.cast_le.2 hcard).trans (hC0Impl _ hPowIdentity_492).2
    rwa [Nat.cast_mul] at h3
  have hDBound := instConjActToConjAct hκ hc (by exact_mod_cast hc0) (by exact_mod_cast hd) hb
  refine ballInclusionInProof_9 p i k i' k' ?_ hxd
  refine le_trans ?_ (le_max_right _ _)
  push_cast
  gcongr

theorem hcomapInProof : IsCMConditionCondition_5 := fun hcomapImpl hG0Impl hG hJImpl minpolyInProof_6 hL hT =>
  minpolyInProof_3 hcomapImpl hG0Impl hG hJImpl minpolyInProof_6 hL hT

end JInvariantUnlikelyIntersections.C
