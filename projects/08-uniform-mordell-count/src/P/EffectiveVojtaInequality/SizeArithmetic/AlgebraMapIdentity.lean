module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

namespace PairCardCondition

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) (b + 2))).trans (hG.2 b)

theorem addBound_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

theorem mulBoundInProof_35 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 2 * b ≤ (b + 2) * (b + 2) := by nlinarith
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem mulBoundInProof_77 {G : ℕ → ℕ} (hG : ValuationCondition G) {b p q r s : ℕ} (hp : p ≤ b) (hq : q ≤ b) (hr : r ≤ b)
    (hs : s ≤ b) : p * q * r * s ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  refine (show p * q * r * s ≤ b * b * b * b by gcongr).trans ?_
  rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases b <;> norm_num
  calc b * b * b * b ≤ (b + 2) ^ 4 := by
        rw [show (b + 2) ^ 4 = (b + 2) * (b + 2) * (b + 2) * (b + 2) by ring]
        gcongr <;> omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  calc G^[i] b ≤ G^[i] b' := hG.1.iterate i hb
    _ ≤ G^[k] (G^[i] b') := Function.id_le_iterate_of_id_le (mulLePow_3 hG) k _
    _ = G^[i + k] b' := by rw [add_comm, Function.iterate_add_apply]

theorem addLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact le_trans (by omega) (mulBoundInProof_35 hG (G^[i] b))

theorem powBoundInProof_95 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (powBoundInProof_6 hL.1 hi le_rfl).trans (hL.2 b)

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e') (ht : Exceptional e t) :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx


theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, support_monomial]
  simp only [one_ne_zero, ite_false, Finset.sum_singleton, coeff_monomial, ite_true, Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem boundedDegreeMvPolynomial_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) := by
  refine ⟨(Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.pderivEqZero P i).trans (hP.1.trans (by omega)), ?_⟩
  have h := Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeTotalDegree P i
  change Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (pderiv i P) ≤ 2 ^ (2 * g)
  have h2 : Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff P ≤ 2 ^ g := hP.2
  calc Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff (pderiv i P) ≤ P.totalDegree * Arithmetic.WittVectorMethod.NumberFieldSide.supportCoeff P := h
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul (hP.1.trans (Nat.lt_two_pow_self).le) h2
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

section Point
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  unfold Arithmetic.V.PointImpl.val
  simp [h]

theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z (one_mem z.A)]
  exact map_one z.φ

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  have hs : (∑ i ∈ s, f i) = ((∑ i ∈ s, (⟨f i, hf i⟩ : z.A) : z.A) : K) := by
    rw [AddSubmonoidClass.coe_finsetSum]
  have hm : (∑ i ∈ s, f i) ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [pointEq z hm]
  simp_rw [pointEq z (hf _)]
  rw [← map_sum]
  congr 1
  exact Subtype.ext hs

theorem mvPolynomialIdentity_3 {ι : Type} (w : ι → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  let hToOverEqSpecIdentity : ι → z.A := fun i => ⟨w i, hw i⟩
  have hs : aeval w P = ((aeval hToOverEqSpecIdentity P : z.A) : K) := by
    rw [← z.A.subtype_apply, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
    rfl
  have hm : aeval w P ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [pointEq z hm]
  have : (⟨aeval w P, hm⟩ : z.A) = aeval hToOverEqSpecIdentity P := Subtype.ext hs
  rw [this, ← RingHom.toIntAlgHom_apply, comp_aeval_apply]
  congr 2
  funext i
  rw [RingHom.toIntAlgHom_apply, pointEq z (hw i)]

theorem detEqMatrix {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (Matrix.of fun i j => z.val (M i j)).det := by
  let MA : Matrix ι ι z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hs : M.det = ((MA.det : z.A) : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  have hm : M.det ∈ z.A := by rw [hs]; exact SetLike.coe_mem _
  refine ⟨hm, ?_⟩
  rw [pointEq z hm]
  have : (⟨M.det, hm⟩ : z.A) = MA.det := Subtype.ext hs
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [MA, pointEq z (hM i j)]

theorem eqOrNeInvZeroEq {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← algebraMapInProof_2 z hy hy', mul_inv_cancel₀ h0, valuationEqOne]
  exact ⟨left_ne_zero_of_mul_eq_one h1, (eq_inv_of_mul_eq_one_right h1)⟩

end Point

theorem mvPolynomialIdentity_9 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem logHeightBound_35 {F : Type} [Field F] [NumberField F] {M : ℕ} (X : Fin (M + 1) → F) (h0 : X 0 = 1)
    (m : Fin (M + 1)) : logHeight₁ (X m) ≤ logHeight X := by
  rw [logHeight₁_eq_logHeight]
  have : ![X m, 1] = X ∘ ![m, 0] := by
    funext i
    fin_cases i <;> simp [h0]
  rw [this]
  exact logHeight_comp_le _ _

theorem logHeightEqFinrank_2 {F : Type} [Field F] [NumberField F] (x : F) :
    logHeight₁ x = finrank ℚ F * ht x := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [ht]
  field_simp

theorem oneLeLog_31 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  linarith [Real.log_nonneg h]

def algebraMapIdentity_9 {n : ℕ} {ν : Type} (p : ν) : Option (Fin n) → Fin n ⊕ ν := fun o => o.elim (Sum.inr p) Sum.inl

theorem injectiveLead {n : ℕ} {ν : Type} (p : ν) : Function.Injective (algebraMapIdentity_9 (n := n) p) := by
  intro a b h
  cases a <;> cases b <;> simp_all [algebraMapIdentity_9]

theorem pderivEqZero_18 {n : ℕ} {ν : Type} [DecidableEq ν] {p q : ν} (h : q ≠ p)
    (Q : MvPolynomial (Option (Fin n)) ℤ) : pderiv (Sum.inr q) (rename (algebraMapIdentity_9 p) Q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hq => ?_
  obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hq)
  cases o <;> simp_all [algebraMapIdentity_9]

theorem tangentGt {K F : Type} [Field K] [CharZero K] [Field F] {n : ℕ} {ν : Type} [Fintype ν]
    [DecidableEq ν] (aevalEqPolynomial : Fin n → Derivation ℚ K K) (ξ : Fin n ⊕ ν → K) (ρ : ν → MvPolynomial (Fin n ⊕ ν) ℤ)
    (hρ : ∀ i, aeval ξ (ρ i) = 0) (hSpanGtWithLp : ∀ s t, aevalEqPolynomial s (ξ (Sum.inl t)) = if t = s then 1 else 0)
    (z : Arithmetic.V.PointImpl K F) (hξ : ∀ l, ξ l ∈ z.A) (hderImpl : ∀ s l, aevalEqPolynomial s (ξ l) ∈ z.A)
    (hjacImpl : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (ρ i))).det ≠ 0) :
    TangentImpl ρ (fun l => z.val (ξ l)) fun s l => z.val (aevalEqPolynomial s (ξ l)) := by
  refine ⟨fun i => ?_, hjacImpl, fun s t => ?_, fun s i => ?_⟩
  · rw [← (mvPolynomialIdentity_3 z ξ hξ (ρ i)).2, hρ i, valueEqZero_2]
  · show z.val (aevalEqPolynomial s (ξ (Sum.inl t))) = _
    rw [hSpanGtWithLp s t]
    by_cases h : s = t
    · subst h; simp [valuationEqOne]
    · simp [Ne.symm h, h, valueEqZero_2]
  · have hp : ∀ l, aeval ξ (pderiv l (ρ i)) ∈ z.A := fun l => (mvPolynomialIdentity_3 z ξ hξ _).1
    have hm : ∀ l, aeval ξ (pderiv l (ρ i)) * aevalEqPolynomial s (ξ l) ∈ z.A := fun l => mul_mem (hp l) (hderImpl s l)
    have key := algebraMapEqSum z Finset.univ _ hm
    rw [← mvPolynomialIdentity_9, hρ i, map_zero, valueEqZero_2] at key
    rw [key.2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [algebraMapInProof_2 z (hp l) (hderImpl s l), (mvPolynomialIdentity_3 z ξ hξ _).2, mul_comm]

theorem matrixNeZero_8 {K F : Type} [Field K] [Field F] {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (ξ : Fin n ⊕ ν → K) (Q : ν → MvPolynomial (Option (Fin n)) ℤ) (z : Arithmetic.V.PointImpl K F) (hξ : ∀ l, ξ l ∈ z.A)
    (hQ : ∀ p, z.val (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p))) ≠ 0) :
    (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (algebraMapIdentity_9 i) (Q i)))).det ≠ 0 := by
  have hdiag : (Matrix.of fun i j => aeval (fun l => z.val (ξ l)) (pderiv (Sum.inr j) (rename (algebraMapIdentity_9 i) (Q i)))) =
      Matrix.diagonal fun p => z.val (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p))) := by
    ext i j
    by_cases h : i = j
    · subst h
      have he : (Sum.inr i : Fin n ⊕ ν) = algebraMapIdentity_9 i none := rfl
      rw [Matrix.of_apply, Matrix.diagonal_apply_eq, he, pderiv_rename (injectiveLead i), aeval_rename,
        (mvPolynomialIdentity_3 z (ξ ∘ algebraMapIdentity_9 i) (fun o => hξ _) _).2]
      rfl
    · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ h, pderivEqZero_18 (Ne.symm h), map_zero]
  rw [hdiag, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ p

theorem addBound_40 {G : ℕ → ℕ} (hG : ValuationCondition G) {b p q : ℕ} (hp : p ≤ b + 2) (hq : q ≤ b + 2) : p * q ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc p * q ≤ (b + 2) * (b + 2) := Nat.mul_le_mul hp hq
    _ = (b + 2) ^ 2 := (sq _).symm
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem matrixIdentity_196 {K F ι : Type} [Field K] [CharZero K] [Field F] {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) (ξ : ι → K)
    (z : Arithmetic.V.PointImpl K F) (I : Fin n → ι) (h0 : ∀ t, ξ (I t) ≠ 0) (hA : ∀ t, ξ (I t) ∈ z.A)
    (hinv : ∀ t, (ξ (I t))⁻¹ ∈ z.A) (hderImpl : ∀ s t, aevalEqPolynomial s (ξ (I t)) ∈ z.A) :
    (Matrix.of fun i j => aevalEqPolynomial j (ξ (I i)) / ξ (I i)).det ∈ z.A ∧
      matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (aevalEqPolynomial s (ξ l))) I =
        z.val (Matrix.of fun i j => aevalEqPolynomial j (ξ (I i)) / ξ (I i)).det := by
  have hM : ∀ i j, (Matrix.of fun i j => aevalEqPolynomial j (ξ (I i)) / ξ (I i)) i j ∈ z.A := fun i j => by
    rw [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (hderImpl j i) (hinv i)
  refine ⟨(detEqMatrix z _ hM).1, ?_⟩
  rw [(detEqMatrix z _ hM).2, matrixDet_3, ← Matrix.det_transpose]
  congr 1
  ext s t
  simp only [Matrix.transpose_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [algebraMapInProof_2 z (hderImpl t s) (hinv s), (eqOrNeInvZeroEq z (hA s) (hinv s) (h0 s)).2]

theorem logHeightBound_6 {F ι : Type} [Field F] [NumberField F] [Fintype ι] {M : ℕ} (x : ι → F)
    (X : Fin (M + 1) → F) (hClosedBallMembership : X 0 = 1) (c g g₀ : ℕ) (hx : ∀ l, ht (x l) ≤ c * (1 + ∑ m, ht (X m)))
    (hc : (g + 1) * card ι * c * (M + 1) ≤ g₀ + 1) :
    (1 / (g₀ + 1) : ℝ) * ∑ l, logHeight₁ (x l) ≤ (1 / (g + 1) : ℝ) * logHeight X + (finrank ℚ F : ℝ) := by
  set d : ℝ := (finrank ℚ F : ℝ)
  set H : ℝ := logHeight X
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hH : 0 ≤ H := logHeight_nonneg X
  have hX : ∑ m, ht (X m) ≤ (M + 1) * (H / d) := by
    have : ∀ m, ht (X m) ≤ H / d := fun m => by
      rw [ht]
      exact div_le_div_of_nonneg_right (logHeightBound_35 X hClosedBallMembership m) hd.le
    calc ∑ m, ht (X m) ≤ ∑ _m : Fin (M + 1), H / d := Finset.sum_le_sum fun m _ => this m
      _ = (M + 1) * (H / d) := by simp
  have hl : ∀ l, logHeight₁ (x l) ≤ c * d + c * (M + 1) * H := fun l => by
    rw [logHeightEqFinrank_2]
    have h1 := hx l
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    calc d * ht (x l) ≤ d * (c * (1 + (M + 1) * (H / d))) := by gcongr; exact h1.trans (by gcongr)
      _ = c * d + c * (M + 1) * H := by field_simp
  have hsum : ∑ l, logHeight₁ (x l) ≤ card ι * (c * d + c * (M + 1) * H) := by
    calc ∑ l, logHeight₁ (x l) ≤ ∑ _l : ι, (c * d + c * (M + 1) * H) := Finset.sum_le_sum fun l _ => hl l
      _ = card ι * (c * d + c * (M + 1) * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcR : ((g : ℝ) + 1) * card ι * c * (M + 1) ≤ g₀ + 1 := by exact_mod_cast hc
  have hA : (card ι : ℝ) * c ≤ g₀ + 1 := by
    refine le_trans ?_ hcR
    have h0 : (0 : ℝ) ≤ card ι * c := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (g + 1) * (M + 1) by nlinarith) h0]
  have hpos : (0 : ℝ) < g₀ + 1 := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  refine hsum.trans ?_
  have hg : (0 : ℝ) < g + 1 := by positivity
  have e1 : (card ι : ℝ) * (c * d) ≤ (g₀ + 1) * d := by nlinarith
  have e2 : (card ι : ℝ) * (c * (M + 1) * H) ≤ (g₀ + 1) * (1 / (g + 1) * H) := by
    rw [← mul_assoc, one_div, ← div_eq_inv_mul, mul_div_assoc']
    rw [le_div_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_right hcR hH]
  nlinarith

end PairCardCondition

open PairCardCondition in
theorem indepCardLeOfInjective : LiftDualConditionCondition_2 := by
  intro G G' liftInProof_38 hL hR hF g P T B _ u logHeightInProof_8 finrankInProof_22 hB hu hJImpl
  classical
  obtain ⟨hCol_6, hCone_2, -, -, -, -, hCompInProof_10, wittVector_118, -⟩ := hL
  have hG : ValuationCondition G := liftInProof_38.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have hx : ∀ b, AlgOfSize g E.y (P.x b) := logHeightInProof_8.2.2.1
  have hT : Function.Injective T := logHeightInProof_8.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := logHeightInProof_8.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := logHeightInProof_8.1; omega
  have hg2 : g + 2 ≤ G g := addBound_28 hG g
  have hPowBound_78 : G g + 2 ≤ G (G g) := addBound_28 hG (G g)
  have hGcdEqLeOfDvd : G (G g) + 2 ≤ G (G (G g)) := addBound_28 hG (G (G g))
  have hSubDepLtOne : G (G (G g)) + 2 ≤ G (G (G (G g))) := addBound_28 hG (G (G (G g)))
  have hPMemS : ∀ β i, AlgOfSize (G g) E.y (u β i) := fun β i =>
    (hCone_2 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    hJImpl β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb hAevalGtElim hQ1Impl using fun p : B × Fin P.n => hCompInProof_10 E (G g) (u p.1 p.2) (hPMemS p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have hInlIdentity_6 : ∀ p, ξ ∘ algebraMapIdentity_9 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (algebraMapIdentity_9 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, hInlIdentity_6]
    exact hAevalGtElim p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := addBound_40 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hIntermediateFieldIdentity_5 : ∀ l, AlgOfSize (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact algOfSize (mulLePow_3 hG g) (hx (T t))
    · exact hPMemS p.1 p.2
  obtain ⟨hUnivImage_5, hUnivImage_4, hFinrankIdentity⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => algOfSize (mulLePow_3 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact hIntermediateFieldIdentity_5 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.hIntermediateFieldEqTop]
      exact IntermediateField.mem_top)

  have hL3 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → AlgOfSize (G^[k] g) E.y f → AlgOfSize (G' g) E.y f :=
    fun hk hf => algOfSize (powBoundInProof_95 liftInProof_38 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, AlgOfSize k E.y f → AlgOfSize (G k) E.y f⁻¹ :=
    fun hf => (hCol_6 E _ _ _ hf hf).2.2.2.1
  have ofSymmApply : ∀ s (p : B × Fin P.n), AlgOfSize (G (G (G g))) E.y (P.aevalEqPolynomial s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize (G (G g)) E.y (m : P.K) := fun m hm =>
      (hCol_6 E _ _ _ (hPMemS p.1 p.2) (hPMemS p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine wittVector_118 E (G (G g)) (P.aevalEqPolynomial s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (algOfSize (mulLePow_3 hG _) (hPMemS p.1 p.2))
    show AlgOfSize (G (G g)) E.y (P.aevalEqPolynomial s (P.x (T l)))
    rw [finrankInProof_22 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have reflInProof_10 : ∀ β, AlgOfSize (G^[6] g) E.y (P.matrixDet (u β))⁻¹ := by
    intro β
    have hNormLeX : ∀ i j, AlgOfSize (G (G (G (G g)))) E.y (P.aevalEqPolynomial j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (hCol_6 E _ _ _ (ofSymmApply j (β, i))
        (algOfSize (mulLePow_3 hG _) (hInv (hPMemS β i)))).2.1
    have hdetImpl := (hCone_2 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.aevalEqPolynomial j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) hNormLeX
    exact hInv hdetImpl
  have hAddLeS : ∀ p : B × Fin P.n, AlgOfSize (G^[5] g) E.y (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((hCone_2 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ algebraMapIdentity_9 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, boundedDegree (mulBoundInProof_35 hG _) (boundedDegreeMvPolynomial_5 (hQb p) none),
        boundedDegreeMvPolynomial_2 _, by simp, by simp⟩)
    rw [hInlIdentity_6]
    cases o with
    | none => exact algOfSize ((mulLePow_3 hG _).trans (mulLePow_3 hG _)) (hPMemS p.1 p.2)
    | some t => exact algOfSize (powBoundInProof_6 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let E3 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let SubPairwiseCondition := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.aevalEqPolynomial q.1 (u q.2.1 q.2.2)
  let FullCondition := Finset.univ.image fun β => (P.matrixDet (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹
  refine ⟨hUnivImage_5 ∪ Finset.univ.image ξ ∪ E3 ∪ SubPairwiseCondition ∪ FullCondition ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := hUnivImage_4.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have c3Impl : E3.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have ofNatCond : SubPairwiseCondition.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact addBound_40 hG (by omega) (by omega))
    have ofNatCond_2 : FullCondition.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have dvdRflAlg : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (hUnivImage_5 ∪ Finset.univ.image ξ ∪ E3 ∪ SubPairwiseCondition ∪ FullCondition ∪ E6).card ≤
        hUnivImage_5.card + (Finset.univ.image ξ).card + E3.card + SubPairwiseCondition.card + FullCondition.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have h6Impl : 6 * G (G g) ≤ G (G (G g)) := addBound_40 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := powBoundInProof_95 liftInProof_38 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, E3, SubPairwiseCondition, FullCondition, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact hL3 (k := 2) (by norm_num) (hUnivImage_4.2 f hf)
    · exact hL3 (k := 1) (by norm_num) (hIntermediateFieldIdentity_5 l)
    · exact hL3 (k := 2) (by norm_num) (hInv (hPMemS p.1 p.2))
    · exact hL3 (k := 3) (by norm_num) (ofSymmApply q.1 q.2)
    · exact hL3 (by norm_num) (reflInProof_10 β)
    · exact hL3 (by norm_num) (hAddLeS p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ hUnivImage_5 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ E3 ∨ f ∈ SubPairwiseCondition ∨ f ∈ FullCondition ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have hAMembership_2 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hMulEqMatrix : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have hLInProof_2 : ∀ s l, P.aevalEqPolynomial s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.aevalEqPolynomial s (P.x (T t)) ∈ z.A
      rw [finrankInProof_22 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have hMvPolynomialLeMax : ∀ β, (P.matrixDet (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have hOneLeMul_3 : ∀ p, (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have comapAlgebraMap_11 : ∀ p, z.val (aeval (ξ ∘ algebraMapIdentity_9 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (eqOrNeInvZeroEq z (mvPolynomialIdentity_3 z (ξ ∘ algebraMapIdentity_9 p) (fun o => hAMembership_2 _) _).1 (hOneLeMul_3 p) (by rw [hInlIdentity_6]; exact hQ1Impl p)).1
  have htan := tangentGt (fun s => P.aevalEqPolynomial s) ξ ρ hρ (fun s t => finrankInProof_22 t s) z hAMembership_2 hLInProof_2
    (matrixNeZero_8 ξ Q z hAMembership_2 comapAlgebraMap_11)
  have hbdImpl : ∀ p, Bounded (G (G (G g))) (ρ p) := fun p =>
    boundedDegreeRename (injectiveLead p) (boundedDegree (mulLePow_3 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) hbdImpl F _ _ htan with hex | hineq
  · exact Or.inl (exceptionalInProof (powBoundInProof_95 liftInProof_38 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.matrixDet (u β)) ∈ z.A ∧ matrixDet_3 (fun l => z.val (ξ l))
      (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) = z.val (P.matrixDet (u β)) := fun β =>
    matrixIdentity_196 (fun s => P.aevalEqPolynomial s) ξ z (I β) (fun t => hu0 β t) (fun t => hAMembership_2 _) (fun t => hMulEqMatrix (β, t))
      (fun s t => hLInProof_2 s _)
  have hNeInProof : ∀ β, matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (eqOrNeInvZeroEq z (hfr β).1 (hMvPolynomialLeMax β) (hJImpl β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => hNeInProof (a w)) (fun w => hNeInProof (b w))
  have heq : infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b =
      infinitePlaceMult (matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.matrixDet (u β))) =
        fun β => matrixDet_3 (fun l => z.val (ξ l)) (fun s l => z.val (P.aevalEqPolynomial s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (mulBoundInProof_77 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := logHeightBound_6 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, valuationEqOne]) (G (G g)) g (G (G (G g)))
    (fun l => hFinrankIdentity F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  set d := finrank ℚ F
  have naturalInequalityAt_7 : d + G (G (G (G g)) + d) ≤ G' (g + d) := by
    have h1 : G (G (G g)) ≤ G^[3] (g + d) := powBoundInProof_6 hG (le_refl 3) (Nat.le_add_right g d)
    have h2 : d ≤ G^[3] (g + d) := powBoundInProof_6 hG (Nat.zero_le 3) (Nat.le_add_left d g)
    have h3 : G (G (G (G g)) + d) ≤ G^[5] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 (addLeMax hG h1 h2)
    have h4 : d ≤ G^[5] (g + d) := powBoundInProof_6 hG (Nat.zero_le 5) (Nat.le_add_left d g)
    exact (addLeMax hG h4 h3).trans (powBoundInProof_95 liftInProof_38 (by norm_num) _)
  have hFinrankIdentity_46 : (d : ℝ) + G (G (G (G g)) + d) ≤ G' (g + d) := by exact_mod_cast naturalInequalityAt_7
  have hL1Impl := oneLeLog_31 F
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  simp only [atSum]
  nlinarith

end Arithmetic.V.EffectiveForm.HeightBounds
