import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace zeroLeOneOneBound

open Arithmetic.V.SchemeSetting

section ImpCongrRightData

variable {F : Type} [Field F]

theorem detIdentity_97 {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem prodEqErase_2 (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (hvImpl : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => hvImpl _)]
    simp only [smul_eq_mul]
    field_simp [hvImpl 0]
    ring

theorem consIdentity_11 {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (hvImpl : ∀ k, v k ≠ 0) :
    adjugateEqPerm D (Fin.cons (g / ∏ k, v k) v) = adjugateEqPerm D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hvImpl k
  unfold adjugateEqPerm
  refine Eq.trans (detIdentity_97 _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, prodEqErase_2 _ v hvImpl]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem consEqSucc_2 {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    adjugateEqPerm E (Fin.cons π u) = adjugateEqPerm (fun r : Fin q => E r.succ) u := by
  unfold adjugateEqPerm
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem consEqSuccAbove_2 {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    adjugateEqPerm E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * adjugateEqPerm (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold adjugateEqPerm
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end ImpCongrRightData


section subringInProof_10

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem polynomialIdentityEqResidue_2 (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem ringHomCongrFunGt (w : O) : ev O φ w = φ w := polynomialIdentityEqResidue_2 O φ _ w.2

theorem vMemLinearMap : ev O φ 1 = 1 := by
  rw [polynomialIdentityEqResidue_2 O φ 1 O.one_mem]
  exact map_one φ

theorem addIdentity_16 {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [polynomialIdentityEqResidue_2 O φ _ hx, polynomialIdentityEqResidue_2 O φ _ hy, polynomialIdentityEqResidue_2 O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem searchProcedureMvPolynomial {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [polynomialIdentityEqResidue_2 O φ _ hx, polynomialIdentityEqResidue_2 O φ _ hy, polynomialIdentityEqResidue_2 O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem mapNegInvZeroEq {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [polynomialIdentityEqResidue_2 O φ _ hx, polynomialIdentityEqResidue_2 O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem ringHomEqCoeff {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, ringHomCongrFunGt, map_sum]
  exact Finset.sum_congr rfl fun a _ => (polynomialIdentityEqResidue_2 O φ _ (h a)).symm

theorem coeffIdentity_16 {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, ringHomCongrFunGt, map_prod]
  exact Finset.prod_congr rfl fun a _ => (polynomialIdentityEqResidue_2 O φ _ (h a)).symm

theorem detEqMatrix_10 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let monomialOrder : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val monomialOrder.det := by
    rw [show Subtype.val monomialOrder.det = O.toSubring.subtype monomialOrder.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact monomialOrder.det.2, ?_⟩
  rw [e, ringHomCongrFunGt, RingHom.map_det]
  congr 1
  ext r j
  simp [monomialOrder, polynomialIdentityEqResidue_2 O φ _ (h r j)]

variable {O φ}

theorem valuationLeOneIffMapDivMem (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have hUMemO : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have hNeInProof : ev O φ u ≠ 0 := by
    rw [polynomialIdentityEqResidue_2 O φ _ hUMemO]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨hUMemO, hNeInProof, hxu, eq_div_of_mul_eq hNeInProof ?_⟩
  rw [← searchProcedureMvPolynomial O φ hxu hUMemO, div_mul_cancel₀ x hu0]

theorem valuationIff_7 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [polynomialIdentityEqResidue_2 O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [searchProcedureMvPolynomial O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [vMemLinearMap]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [addIdentity_16 O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [polynomialIdentityEqResidue_2 O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [mapNegInvZeroEq O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have hvImpl : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((valuationIff_7 hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hvImpl
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, hvImpl, inv_one]
        have levelInProof_20 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← searchProcedureMvPolynomial O φ levelInProof_20 hx, inv_mul_cancel₀ hx0, vMemLinearMap]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨levelInProof_20, he ▸ h⟩
    · right
      have levelInProof_20 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨levelInProof_20, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 levelInProof_20
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(valuationIff_7 hφ levelInProof_20).2 hlt]
      exact V.zero_mem

theorem iffIff_2 (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end subringInProof_10

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem appendEqAdd_2 {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    natDegreeIdentity L (Fin.append c c') (Fin.append y y') = natDegreeIdentity L c y + natDegreeIdentity L c' y' := by
  simp [natDegreeIdentity, Fin.sum_univ_add]

theorem valueIdentity_13 {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * adjugateEqPerm Δ (Fin.append y y' a) =
      ∑ a, c a * adjugateEqPerm Δ (y a) + ∑ a, c' a * adjugateEqPerm Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem appendEqAdd_3 {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    srcStrictBound D (Fin.append c c') (Fin.append y y') = srcStrictBound D c y + srcStrictBound D c' y' := by
  simp [srcStrictBound, Fin.sum_univ_add]

end Append

section MatrixAttributeFromColsData

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem valueEqZero_293 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem aevalNeZero_35 {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem valuationEqOne_131 {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem oMembership_45 {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure IndepCondition (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  hValueNeZero : π ≠ 0
  hOMembership : π ∈ O
  hValuationLtOne : O.valuation π < 1
  hMem_2 : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem oMembership_53 {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : adjugateEqPerm E u ∈ O := by
  let monomialOrder : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : adjugateEqPerm E u = Subtype.val monomialOrder.det := by
    unfold adjugateEqPerm
    rw [show Subtype.val monomialOrder.det = O.toSubring.subtype monomialOrder.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact monomialOrder.det.2

theorem succAboveIdentity_7 (S : IndepCondition O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (adjugateEqPerm (fun r => D (i.succAbove (E r))) u) =
      adjugateEqPerm (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (detEqMatrix_10 O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.hMem_2 _ _ (hu k)).2
  unfold adjugateEqPerm
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem addEqSum_20 (S : IndepCondition O φ D D' π i) (hEval : SubalgebraIsFractionRingCondition_3) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : natDegreeIdentity ℂ c y = natDegreeIdentity ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      natDegreeIdentity ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * adjugateEqPerm (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * adjugateEqPerm (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (appendEqAdd_2 _ _ _ _).symm
  have hvalImpl := ((hEval ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [hvalImpl, valueIdentity_13, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * adjugateEqPerm Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * adjugateEqPerm (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [consEqSucc_2 Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.hValueNeZero]
    rfl
  simp only [hα]
  have hUMemO : ∀ a k, u a k ∈ O := fun a k => valueEqZero_293 ((hg a).2 k)
  have hHgIdentity_3 : ∀ a k, u' a k ∈ O := fun a k => valueEqZero_293 ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := valuationLeOneIffMapDivMem S.hφ (hg a).1 (valuationEqOne_131 _ (hg a).2)
    exact ⟨h1, by rw [h2, (coeffIdentity_16 O φ _ (hUMemO a)).2]⟩
  have hHouseEqBy_2 : ∀ a, adjugateEqPerm (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    oMembership_53 _ (fun r => S.hMem_2 _) _ (hUMemO a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (valuationLeOneIffMapDivMem S.hφ (hg' b).1 (valuationEqOne_131 _ (hg' b).2)).2.2.1
  have hDepIdentity_5 : ∀ b, adjugateEqPerm Δ (u' b) ∈ O := fun b => oMembership_53 _ (fun r => S.hMem_2 _) _ (hHgIdentity_3 b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * adjugateEqPerm Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * adjugateEqPerm Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (hDepIdentity_5 b)
    refine ⟨mul_mem S.hOMembership h1, ?_⟩
    rw [searchProcedureMvPolynomial O φ S.hOMembership h1, (valuationIff_7 S.hφ S.hOMembership).2 S.hValuationLtOne, zero_mul]
  have hAestronglyMeasurableIdentity : ∀ a, g a / (∏ k, u a k) * adjugateEqPerm (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (hHouseEqBy_2 a)
  rw [addIdentity_16 O φ (ringHomEqCoeff O φ _ hAestronglyMeasurableIdentity).1 (ringHomEqCoeff O φ _ fun b => (hβ b).1).1, (ringHomEqCoeff O φ _ hAestronglyMeasurableIdentity).2,
    (ringHomEqCoeff O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [searchProcedureMvPolynomial O φ (hA a).1 (hHouseEqBy_2 a), (hA a).2, succAboveIdentity_7 S J (u a) (hUMemO a)]

end MatrixAttributeFromColsData

end zeroLeOneOneBound

theorem zeroLeOneOneBound : SchemeSettingIsCMConditionCondition := by
  intro hquotInProof hEval hEval_13 hconsInProof hRootInProof_3 injectiveAlgebraMap_26 K _ _ X p t O D z c y i hMulDistinct_3 htrImpl hdInProof hD hzO hMem_2
    hu differentiableOnEqExp
  obtain ⟨torsionPoints_3, hAlgebraMapNeZero_2, hValueNeZero⟩ := hquotInProof ℂ K X O hdInProof
  have hValuationLtOne : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : ValuationConditionValuationCondition O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := hValueNeZero.2 a ha
    have h1 : O.valuation hAlgebraMapNeZero_2 < 1 := (hValueNeZero.1.2 hAlgebraMapNeZero_2).2 le_rfl
    have e : O.valuation hAlgebraMapNeZero_2 = O.valuation (z i) :=
      le_antisymm ((hu.2 hAlgebraMapNeZero_2).1 h1) ((hValueNeZero.1.2 (z i)).1 hValuationLtOne)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, hPolynomialEqEval, hclosedInProof_6, hHDInProof_3, hHDInProof_2, hD'⟩ :=
    injectiveAlgebraMap_26 ℂ K X (p + 1) O D (fun l => ⟨z l, hzO l⟩) i hMem_2 htrImpl hdInProof hD hu
  have S : zeroLeOneOneBound.IndepCondition O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      hValueNeZero := hu.1
      hOMembership := hzO i
      hValuationLtOne := hValuationLtOne
      hMem_2 := hMem_2
      hD' := fun a w hw => by
        rw [zeroLeOneOneBound.polynomialIdentityEqResidue_2 O φ _ hw, zeroLeOneOneBound.polynomialIdentityEqResidue_2 O φ _ (hMem_2 _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, subalgebraCoreCondition, ofRealInv_2, hg1, hCardEqBy_11, hOneDistinct_2⟩ :=
    hRootInProof_3 ℂ K p O O (z i) (natDegreeIdentity ℂ c y) hdisc (differentiableOnEqExp O torsionPoints_3)
  have hUMemO : ∀ a k, u1 a k ∈ O := fun a k => zeroLeOneOneBound.valueEqZero_293 ((hg1 a).2 k)
  have hLogIdentity_87 : ValuationSubringAlgebraMapCondition_2 (natDegreeIdentity ℂ (fun a => zeroLeOneOneBound.ev O φ (g1 a) /
      ∏ k, zeroLeOneOneBound.ev O φ (u1 a k)) (fun a k => zeroLeOneOneBound.ev O φ (u1 a k))) := by
    intro V hV
    have subfieldInvFun : ∀ a : ℂ, algebraMap ℂ K a ∈ zeroLeOneOneBound.comp O φ hφ V := fun a =>
      ⟨torsionPoints_3 a, by rw [zeroLeOneOneBound.polynomialIdentityEqResidue_2 O φ _ (torsionPoints_3 a), hPolynomialEqEval]; exact hV a⟩
    obtain ⟨s2, s2', g2, primrecGtUnpair, hMulLeMulOfNonnegRightIdentity_2, hDivisors, hg2, hFinrankEqFinrankSelf, hPowEqMul_2⟩ :=
      hRootInProof_3 ℂ K p O (zeroLeOneOneBound.comp O φ hφ V) (z i) (natDegreeIdentity ℂ c y) hdisc
        (differentiableOnEqExp _ subfieldInvFun)
    have hValuationIdentity_83 : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (primrecGtUnpair a k) = 1 := fun a =>
      ⟨((zeroLeOneOneBound.iffIff_2 O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have hValuationIdentity_134 : ∀ a, hMulLeMulOfNonnegRightIdentity_2 a ∈ O ∧ ∀ k, O.valuation (hDivisors a k) = 1 := fun a =>
      ⟨((zeroLeOneOneBound.iffIff_2 O φ hφ V _).1 (hFinrankEqFinrankSelf a).1).1, (hFinrankEqFinrankSelf a).2⟩
    have heq : natDegreeIdentity ℂ (fun a => zeroLeOneOneBound.ev O φ (g1 a) /
        ∏ k, zeroLeOneOneBound.ev O φ (u1 a k)) (fun a k => zeroLeOneOneBound.ev O φ (u1 a k)) =
        natDegreeIdentity ℂ (fun a => zeroLeOneOneBound.ev O φ (g2 a) / ∏ k, zeroLeOneOneBound.ev O φ (primrecGtUnpair a k))
          (fun a k => zeroLeOneOneBound.ev O φ (primrecGtUnpair a k)) := by
      refine ((hEval ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), hzO _⟩) hHDInProof_2 (fun J _ => ?_)
      exact (zeroLeOneOneBound.addEqSum_20 S hEval c y g1 u1 subalgebraCoreCondition ofRealInv_2 hg1 hCardEqBy_11 hOneDistinct_2 J).symm.trans
        (zeroLeOneOneBound.addEqSum_20 S hEval c y g2 primrecGtUnpair hMulLeMulOfNonnegRightIdentity_2 hDivisors hValuationIdentity_83 hValuationIdentity_134 hPowEqMul_2 J)
    rw [heq]
    exact ⟨s2, fun a => zeroLeOneOneBound.ev O φ (g2 a), fun a k => zeroLeOneOneBound.ev O φ (primrecGtUnpair a k),
      fun a => ((zeroLeOneOneBound.iffIff_2 O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have hSuccAboveIdentity_4 := hMulDistinct_3 κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), hzO _⟩) hclosedInProof_6 hHDInProof_3 hLogIdentity_87
    hHDInProof_2
  have happ := hOneDistinct_2.trans (zeroLeOneOneBound.appendEqAdd_2 _ _ _ _).symm
  have hsrc : srcStrictBound D c y = srcStrictBound D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => subalgebraCoreCondition a / ∏ k, ofRealInv_2 a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) ofRealInv_2) := by
    rw [← hconsInProof ℂ K (p + 1) t D z c y hD, ← hconsInProof ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(hEval_13 ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, zeroLeOneOneBound.appendEqAdd_3]
  refine add_mem ?_ ?_
  · show ∑ a, adjugateEqPerm D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have htermImpl : ∀ a, adjugateEqPerm D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (adjugateEqPerm (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have hvImpl : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using zeroLeOneOneBound.aevalNeZero_35 ((hg1 a).2 k)
      have h := zeroLeOneOneBound.consIdentity_11 D (g1 a) _ hvImpl
      rw [Fin.prod_cons] at h
      rw [h, zeroLeOneOneBound.consEqSuccAbove_2 D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [htermImpl]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => zeroLeOneOneBound.oMembership_45 (hg1 a).1 (hUMemO a)
    have hBlockSizeEqLeTrans : ∀ a, adjugateEqPerm (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        zeroLeOneOneBound.ev O φ (adjugateEqPerm (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        adjugateEqPerm D' (Fin.cons (zeroLeOneOneBound.ev O φ (g1 a)) fun k => zeroLeOneOneBound.ev O φ (u1 a k)) /
          ∏ k, zeroLeOneOneBound.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := zeroLeOneOneBound.valuationLeOneIffMapDivMem hφ
        (zeroLeOneOneBound.oMembership_53 _ (fun r => hMem_2 _) _ (hcons a))
        (zeroLeOneOneBound.valuationEqOne_131 _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := zeroLeOneOneBound.succAboveIdentity_7 S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (zeroLeOneOneBound.coeffIdentity_16 O φ _ (hUMemO a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := zeroLeOneOneBound.ringHomEqCoeff O φ _ fun a => (hBlockSizeEqLeTrans a).1
    have hzeroImpl : zeroLeOneOneBound.ev O φ (∑ a, adjugateEqPerm (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← hSuccAboveIdentity_4]
      unfold srcStrictBound
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hBlockSizeEqLeTrans a).2]
      have hNeInProof : ∀ k, zeroLeOneOneBound.ev O φ (u1 a k) ≠ 0 := fun k =>
        (zeroLeOneOneBound.valuationLeOneIffMapDivMem hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (zeroLeOneOneBound.consIdentity_11 D' _ _ hNeInProof).symm
    have hlt := (zeroLeOneOneBound.valuationIff_7 hφ hsum.1).1 hzeroImpl
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, adjugateEqPerm D (Fin.cons (subalgebraCoreCondition b / ∏ k, ofRealInv_2 b k) (ofRealInv_2 b)) ∈ O
    refine sum_mem fun b _ => ?_
    have hvImpl : ∀ k, ofRealInv_2 b k ≠ 0 := fun k => zeroLeOneOneBound.aevalNeZero_35 ((hCardEqBy_11 b).2 k)
    rw [zeroLeOneOneBound.consIdentity_11 D (subalgebraCoreCondition b) (ofRealInv_2 b) hvImpl]
    exact (zeroLeOneOneBound.valuationLeOneIffMapDivMem hφ (zeroLeOneOneBound.oMembership_53 D hMem_2 _
      (zeroLeOneOneBound.oMembership_45 (hCardEqBy_11 b).1 fun k => zeroLeOneOneBound.valueEqZero_293 ((hCardEqBy_11 b).2 k)))
      (zeroLeOneOneBound.valuationEqOne_131 _ (hCardEqBy_11 b).2)).2.2.1


end Arithmetic.RegularForms
