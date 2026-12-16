module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm.Field
open Fintype (card)

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma exceptionalInProof {σ F : Type} [CommRing F] {t : σ → F} {e e' : ℕ} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private lemma boundedDegreeMvPolynomial_5 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded g P) : Bounded (2 * g) (pderiv i P) := by
  classical
  have hmem : ∀ m ∈ (pderiv i P).support, m + Finsupp.single i 1 ∈ P.support := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have hdegImpl : ∀ m ∈ (pderiv i P).support, m i + 1 ≤ g := fun m hm ↦ by
    have h := (monomial_le_degreeOf i (hmem m hm)).trans
      ((degreeOf_le_totalDegree P i).trans hP.1)
    simpa using h
  refine ⟨Finset.sup_le fun m hm ↦ ?_, ?_⟩
  · have h := le_totalDegree (hmem m hm)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl] at h
    have := hP.1
    change (m.sum fun _ e ↦ e) ≤ 2 * g
    omega
  · calc ∑ m ∈ (pderiv i P).support, ((pderiv i P).coeff m).natAbs
        ≤ ∑ m ∈ (pderiv i P).support, g * (P.coeff (m + Finsupp.single i 1)).natAbs := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hc : ((m i : ℤ) + 1).natAbs = m i + 1 := by omega
          rw [coeff_pderiv, Int.natAbs_mul, hc, mul_comm]
          exact Nat.mul_le_mul_right _ (hdegImpl m hm)
      _ = g * ∑ m ∈ (pderiv i P).support.image (· + Finsupp.single i 1), (P.coeff m).natAbs := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ add_right_cancel h]
      _ ≤ g * 2 ^ g := by
          refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset fun m hm ↦ ?_).trans hP.2)
          obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hm
          exact hmem m' hm'
      _ ≤ 2 ^ (2 * g) := by
          rw [two_mul, pow_add]
          exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le

private lemma mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private lemma powLeSize {G : ℕ → ℕ} (hG : ValuationCondition G) {i j a b : ℕ} (hij : i ≤ j) (hab : a ≤ b) :
    G^[i] a ≤ G^[j] b :=
  (Function.monotone_iterate_of_id_le (mulLePow_3 hG) hij a).trans (hG.1.iterate j hab)

private lemma addLePow_177 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b x y : ℕ} (hij : i < j)
    (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) : x + y ≤ G^[j] b ∧ x * y ≤ G^[j] b := by
  suffices h : x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b from
    ⟨h.1.trans (powLeSize hG hij le_rfl), h.2.trans (powLeSize hG hij le_rfl)⟩
  rw [Function.iterate_succ_apply']
  have h1 : (G^[i] b + 2) ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 (G^[i] b)
  have h3 := Nat.mul_le_mul hx hy
  constructor <;> nlinarith

private lemma cardUnionLeAddLeAdd {τ K : Type} [Field K] [DecidableEq K] {y : τ → K} {a b : ℕ}
    {s t : Finset K} (hs : FormsNcardCondition a y s) (ht : FormsNcardCondition b y t) : FormsNcardCondition (a + b) y (s ∪ t) :=
  ⟨(Finset.card_union_le s t).trans (Nat.add_le_add hs.1 ht.1), fun x hx ↦
    (Finset.mem_union.1 hx).elim (fun h ↦ algOfSize (Nat.le_add_right a b) (hs.2 x h))
      fun h ↦ algOfSize (Nat.le_add_left b a) (ht.2 x h)⟩

private lemma univImage_38 {τ ι K : Type} [Field K] [DecidableEq K] [Fintype ι] {y : τ → K} {a : ℕ}
    (f : ι → K) (hf : ∀ i, AlgOfSize a y (f i)) (hc : card ι ≤ a) :
    FormsNcardCondition a y (Finset.univ.image f) :=
  ⟨Finset.card_image_le.trans (by simpa using hc), by simpa using hf⟩

private lemma unfoldInProof_3 {τ K : Type} [Field K] {y : τ → K} {a b : ℕ} {s : Finset K} (h : a ≤ b)
    (hs : FormsNcardCondition a y s) : FormsNcardCondition b y s :=
  ⟨hs.1.trans h, fun x hx ↦ algOfSize h (hs.2 x hx)⟩

private lemma pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private lemma valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z (one_mem z.A)]
  exact map_one z.φ

private lemma valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ

private lemma algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := algebraMapInProof_2 z hy hi
  rw [mul_inv_cancel₀ h0, valuationEqOne] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma algebraMapEqSum {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : PointImpl K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [pointEq z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (pointEq z (hf i)).symm

private lemma mvPolynomialIdentity_3 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set hToOverEqSpecIdentity : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval hToOverEqSpecIdentity P : K) = aeval w P := comp_aeval_apply hToOverEqSpecIdentity z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval hToOverEqSpecIdentity P) = aeval (fun l ↦ z.φ (hToOverEqSpecIdentity l)) P :=
    comp_aeval_apply hToOverEqSpecIdentity z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval hToOverEqSpecIdentity P).2, ?_⟩
  rw [← h1, pointEq z (aeval hToOverEqSpecIdentity P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (pointEq z (hw l)).symm))

private lemma detEqMatrix {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : PointImpl K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set MA : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (MA.det : K) = M.det :=
    (RingHom.map_det z.A.subtype MA).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, pointEq z MA.det.2]
  refine (RingHom.map_det z.φ MA).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (pointEq z (hM i j)).symm)

private lemma mvPolynomialIdentity_9 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma exceptionalLeLogHeight_5 {e : ℕ → ℕ} {coeffEqSupport : ℕ → ℕ → ℕ} (hF : MvPolynomialCardCondition_4 e coeffEqSupport) (P : Pair)
    (T : Fin P.n → Fin (P.M + 1)) (hD : ArithmeticEffectiveFormCondition P T) {B : Type} [Fintype B]
    (u : B → Fin P.n → P.K) (addSubmonoidInProof : B × Fin P.n → MvPolynomial (Option (Fin P.n)) ℤ) (valuationLtIsAlgebraic : ℕ)
    (hcard : P.n + card B * P.n ≤ valuationLtIsAlgebraic) (hb : ∀ p, Bounded valuationLtIsAlgebraic (addSubmonoidInProof p))
    (h0 : ∀ p, aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (addSubmonoidInProof p) = 0)
    {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) (hxA : ∀ t, P.x (T t) ∈ z.A)
    (hMem_23 : ∀ β i, u β i ∈ z.A) (extraInProof_2 : ∀ β i, (u β i)⁻¹ ∈ z.A)
    (hdA : ∀ s β i, P.aevalEqPolynomial s (u β i) ∈ z.A) (hJImpl : ∀ β, z.val (P.matrixDet (u β)) ≠ 0)
    (hq : ∀ p, z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (addSubmonoidInProof p))) ≠ 0) :
    Exceptional (e valuationLtIsAlgebraic) (fun i ↦ z.val (P.x (T i))) ∨ ∀ a b,
      infinitePlaceMult (fun β ↦ z.val (P.matrixDet (u β))) (fun β i ↦ z.val (u β i)) a b ≤
        (1 / (valuationLtIsAlgebraic + 1) : ℝ) * (∑ t, logHeight₁ (z.val (P.x (T t))) +
          ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2))) +
        coeffEqSupport valuationLtIsAlgebraic (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ hJImpl β (by
    have h' : P.matrixDet (u β) = 0 := Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h]
    rw [h', valueEqZero_2])
  set Y : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t ↦ P.x (T t)) fun p ↦ u p.1 p.2 with hY
  have hMulEqTrace : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr p => exact hMem_23 _ _
  have hPowEqLtTwoPowSelf_2 : ∀ s l, P.aevalEqPolynomial s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t =>
      change P.aevalEqPolynomial s (P.x (T t)) ∈ z.A
      rw [hD t s]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | inr p => exact hdA s p.1 p.2
  let emb : B × Fin P.n → Option (Fin P.n) → Fin P.n ⊕ B × Fin P.n := fun p o ↦
    o.elim (.inr p) .inl
  have hembImpl : ∀ p, Function.Injective (emb p) := by
    intro p a b h
    cases a <;> cases b <;> simp_all [emb]
  have hDifferentiableOnIdentity : ∀ p, Y ∘ emb p = fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T) := fun p ↦
    funext fun o ↦ by cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p ↦ rename (emb p) (addSubmonoidInProof p)
  have kInProof : ∀ p, aeval Y (ρ p) = 0 := fun p ↦ by
    change aeval Y (rename (emb p) (addSubmonoidInProof p)) = 0
    rw [aeval_rename, hDifferentiableOnIdentity]
    exact h0 p
  let X : Fin P.n ⊕ B × Fin P.n → F := fun l ↦ z.val (Y l)
  let v : Fin P.n → Fin P.n ⊕ B × Fin P.n → F := fun s l ↦ z.val (P.aevalEqPolynomial s (Y l))
  have htan : TangentImpl ρ X v := by
    refine ⟨fun p ↦ ?_, ?_, fun s t ↦ ?_, fun s p ↦ ?_⟩
    · exact (mvPolynomialIdentity_3 z Y hMulEqTrace (ρ p)).2.symm.trans (by rw [kInProof, valueEqZero_2])
    · have hdiag : (Matrix.of fun p p' ↦ aeval X (pderiv (Sum.inr p') (ρ p))) =
          Matrix.diagonal fun p ↦
            z.val (aeval (fun o ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (addSubmonoidInProof p))) := by
        ext p p'
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval X (pderiv (emb p none) (rename (emb p) (addSubmonoidInProof p))) = _
          rw [pderiv_rename (hembImpl p)]
          exact (mvPolynomialIdentity_3 z Y hMulEqTrace _).2.symm.trans (congrArg z.val (by rw [aeval_rename, hDifferentiableOnIdentity]))
        · have h' : Sum.inr p' ∉ (rename (emb p) (addSubmonoidInProof p)).vars := fun hvImpl ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ hvImpl)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval X (pderiv (Sum.inr p') (rename (emb p) (addSubmonoidInProof p))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun p _ ↦ hq p
    · change z.val (P.aevalEqPolynomial s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [valuationEqOne]
      · simp [h, Ne.symm h, valueEqZero_2]
    · have hch := mvPolynomialIdentity_9 (P.aevalEqPolynomial s) Y (ρ p)
      rw [kInProof, map_zero] at hch
      rw [← valueEqZero_2 z, hch, algebraMapEqSum z _ fun l ↦ mul_mem (mvPolynomialIdentity_3 z Y hMulEqTrace _).1 (hPowEqLtTwoPowSelf_2 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [algebraMapInProof_2 z (mvPolynomialIdentity_3 z Y hMulEqTrace _).1 (hPowEqLtTwoPowSelf_2 s l), (mvPolynomialIdentity_3 z Y hMulEqTrace _).2]
      exact mul_comm _ _
  have hjacImpl : ∀ β, matrixDet_3 X v (fun s ↦ Sum.inr (β, s)) = z.val (P.matrixDet (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.aevalEqPolynomial s (u β t)) / z.val (u β t)).det = _
    rw [Pair.matrixDet, detEqMatrix z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, algebraMapInProof_2 z (hdA s β t) (extraInProof_2 β t),
        (eqOrNeInvZeroEq z (hMem_23 β t) (extraInProof_2 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hdA j β i) (extraInProof_2 β i)
  have hsum : ∑ l, logHeight₁ (X l) = ∑ t, logHeight₁ (z.val (P.x (T t))) +
      ∑ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) := Fintype.sum_sum_type _
  rcases hF valuationLtIsAlgebraic (Fin P.n) (B × Fin P.n) ρ (by simpa using hcard)
    (fun p ↦ boundedDegreeRename (hembImpl p) (hb p)) F X v htan with hex | hinImpl
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := hinImpl (fun w s ↦ Sum.inr (a w, s)) (fun w s ↦ Sum.inr (b w, s))
      (fun w ↦ by rw [hjacImpl]; exact hJImpl _) (fun w ↦ by rw [hjacImpl]; exact hJImpl _)
    have hfsImpl : infinitePlaceMult (matrixDet_3 X v) (fun I s ↦ X (I s)) (fun w s ↦ Sum.inr (a w, s))
        (fun w s ↦ Sum.inr (b w, s)) =
        infinitePlaceMult (fun β ↦ z.val (P.matrixDet (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [infinitePlaceMult, hjacImpl]
      rfl
    rw [← hfsImpl, ← hsum]
    exact h

private lemma exceptionalLeErr {σ ι : Type} [Fintype σ] [Fintype ι] (a : σ → ℝ) (b : ι → ℝ)
    {H d c m L C D : ℝ} {g valuationLtIsAlgebraic : ℕ} (ha : ∀ t, a t ≤ H) (hb : ∀ p, b p ≤ c * (d + m * H))
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hc : 0 ≤ c) (hm : 1 ≤ m) (hL : 0 ≤ L)
    (hK : (card σ + card ι * c * m) * (g + 1) ≤ valuationLtIsAlgebraic + 1) (hC : d + C ≤ D) :
    (1 / (valuationLtIsAlgebraic + 1) : ℝ) * (∑ t, a t + ∑ p, b p) + C * (1 + L) ≤
      (1 / (g + 1) : ℝ) * H + D * (1 + L) := by
  have h1 : ∑ t, a t ≤ card σ * H := by
    calc ∑ t, a t ≤ ∑ _t : σ, H := Finset.sum_le_sum fun t _ ↦ ha t
      _ = card σ * H := by simp
  have h2 : ∑ p, b p ≤ card ι * (c * m * (d + H)) := by
    calc ∑ p, b p ≤ ∑ _p : ι, c * m * (d + H) := Finset.sum_le_sum fun p _ ↦ (hb p).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hm (mul_nonneg hc hd),
            mul_le_mul_of_nonneg_left hm (mul_nonneg hc hH)])
      _ = card ι * (c * m * (d + H)) := by simp
  have hS : ∑ t, a t + ∑ p, b p ≤ (card σ + card ι * c * m) * (d + H) := by
    have : (card σ : ℝ) * H ≤ card σ * (d + H) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hgs : (0 : ℝ) < valuationLtIsAlgebraic + 1 := by positivity
  have h3 : (1 / (valuationLtIsAlgebraic + 1) : ℝ) * (∑ t, a t + ∑ p, b p) ≤ (1 / (g + 1) : ℝ) * (d + H) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
    have isIntegralInProof_187 : 0 ≤ d + H := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hK isIntegralInProof_187]
  have h4 : (1 / (g + 1) : ℝ) * d ≤ d * (1 + L) := by
    rw [one_div_mul_eq_div]
    exact (div_le_self hd (by linarith)).trans (by nlinarith)
  have h5 : (d + C) * (1 + L) ≤ D * (1 + L) := mul_le_mul_of_nonneg_right hC (by linarith)
  nlinarith

theorem indepCardLeOfInjective : LiftDualConditionCondition_2 := by
  classical
  intro G G' hL hS hR hF g P T B _ u hP hD hB hu hJImpl
  obtain ⟨phiInProof_4, hRLeA, -, -, -, -, isIntegralInProof_185, hDe, -⟩ := hS
  have hG := hL.1
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have hDerivativeIdentity_2 : g + 1 ≤ G g := by
    have h1 : (g + 2) ^ 1 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    simp only [pow_one] at h1
    omega
  have hM : P.M + 1 ≤ G^[1] g := by have := hP.1; change _ ≤ G g; omega
  have hn1 : P.n ≤ G^[1] g := hn.trans hM
  have hB1 : card B ≤ G^[1] g := hB.trans (mulLePow_3 hG g)
  have hg1 : g + 1 ≤ G^[1] g := hDerivativeIdentity_2
  have lv : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h ↦ powLeSize hG h le_rfl
  have hx : ∀ b, AlgOfSize g E.y (P.x b) := hP.2.2.1
  obtain ⟨-, -, -, -, -, hMulLeJ⟩ := phiInProof_4 E g (P.x 0) (P.x 0) (hx 0) (hx 0)
  have hu1 : ∀ β i, AlgOfSize (G g) E.y (u β i) := fun β i ↦
    (hRLeA E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hdy : ∀ s t, AlgOfSize (G g) E.y (P.aevalEqPolynomial s (E.y t)) := fun s t ↦ by
    change AlgOfSize (G g) E.y (P.aevalEqPolynomial s (P.x (T t)))
    rw [hD t s]
    split_ifs
    · simpa using hMulLeJ 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hMulLeJ 0 (by simp)
  have hdu : ∀ s β i, AlgOfSize (G (G g)) E.y (P.aevalEqPolynomial s (u β i)) := fun s β i ↦
    hDe E (G g) (P.aevalEqPolynomial s) (u β i) ⟨by change card (Fin P.n) ≤ G g; simpa using hn1,
      by change card (Fin P.n) ≤ G g; simpa using hn1, hdy s⟩ (hu1 β i)
  have hui : ∀ β i, AlgOfSize (G (G g)) E.y (u β i)⁻¹ := fun β i ↦
    (phiInProof_4 E (G g) _ _ (hu1 β i) (hu1 β i)).2.2.2.1
  have hNormLeX : ∀ β i s, AlgOfSize (G (G (G g))) E.y (P.aevalEqPolynomial s (u β i) / u β i) := fun β i s ↦ by
    rw [div_eq_mul_inv]
    exact (phiInProof_4 E (G (G g)) _ _ (hdu s β i) (hui β i)).2.1
  have hJs : ∀ β, AlgOfSize (G (G (G (G g)))) E.y (P.matrixDet (u β)) := fun β ↦
    (hRLeA E (G (G (G g))) (Fin P.n)).2 _ (by simpa using hn1.trans (lv (by norm_num : 1 ≤ 3)))
      fun i s ↦ hNormLeX β i s
  have hJi : ∀ β, AlgOfSize (G (G (G (G (G g))))) E.y (P.matrixDet (u β))⁻¹ := fun β ↦
    (phiInProof_4 E _ _ _ (hJs β) (hJs β)).2.2.2.1
  choose addSubmonoidInProof hPb hP0 realInProof_31 using fun p : B × Fin P.n ↦ isIntegralInProof_185 E (G g) (u p.1 p.2) (hu1 p.1 p.2)
  set q : B × Fin P.n → P.K := fun p ↦
    aeval (fun o : Option (Fin P.n) ↦ o.elim (u p.1 p.2) (P.x ∘ T)) (pderiv none (addSubmonoidInProof p)) with hq
  have hqs : ∀ p, AlgOfSize (G (G (G (G g)))) E.y (q p) := by
    intro p
    have hw : ∀ o : Option (Fin P.n),
        AlgOfSize (G (G (G g))) E.y (o.elim (u p.1 p.2) (P.x ∘ T)) := by
      intro o
      have h13 := powLeSize hG (by norm_num : 1 ≤ 3) (le_refl g)
      cases o with
      | none => exact algOfSize h13 (hu1 p.1 p.2)
      | some t =>
        exact algOfSize h13 ((phiInProof_4 E g (P.x 0) (P.x 0) (hx 0) (hx 0)).2.2.2.2.1 t)
    refine (hRLeA E _ (Option (Fin P.n))).1 _ (q p) hw ⟨pderiv none (addSubmonoidInProof p), 1, ?_, boundedDegreeMvPolynomial_2 _,
      by simp, by simp [hq]⟩
    refine boundedDegree ?_ (boundedDegreeMvPolynomial_5 none (hPb p))
    have h := (addLePow_177 hG (i := 2) (j := 3) (b := g) (by norm_num) le_rfl le_rfl).1
    change 2 * G^[2] g ≤ G^[3] g
    omega
  have hDegreeOfNeZero : ∀ p, AlgOfSize (G (G (G (G (G g))))) E.y (q p)⁻¹ := fun p ↦
    (phiInProof_4 E _ _ _ (hqs p) (hqs p)).2.2.2.1
  have hCBound_2 : card B * P.n ≤ G^[1] g := by
    change _ ≤ G g
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    have h3 := Nat.mul_le_mul hB (hn.trans (show P.M + 1 ≤ g + 1 by have := hP.1; omega))
    nlinarith
  obtain ⟨comapBound_17, hHalfPos, hH⟩ := hR E (G g) (Fin (P.M + 1)) P.x
    (Finset.univ.image fun p : B × Fin P.n ↦ u p.1 p.2)
    ⟨by change card (Fin P.n) ≤ G g; simpa using hn1, by simpa using hM,
      fun l ↦ algOfSize (mulLePow_3 hG g) (hx l)⟩
    (univImage_38 _ (fun p ↦ hu1 p.1 p.2) (by simpa using hCBound_2))
    (fun f _ ↦ by rw [show gen P.x = ⊤ from P.hIntermediateFieldEqTop]; exact IntermediateField.mem_top)
  let extra : Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕ B ⊕
      (B × Fin P.n) ⊕ (B × Fin P.n) → P.K :=
    Sum.elim P.x <| Sum.elim (fun p ↦ u p.1 p.2) <| Sum.elim (fun p ↦ (u p.1 p.2)⁻¹) <|
      Sum.elim (fun p ↦ P.aevalEqPolynomial p.1 (u p.2.1 p.2.2)) <| Sum.elim (fun β ↦ P.matrixDet (u β)) <|
      Sum.elim (fun β ↦ (P.matrixDet (u β))⁻¹) <| Sum.elim q fun p ↦ (q p)⁻¹
  have hN : ∀ k ≤ 5, G^[k] g ≤ G^[5] g := fun k hk ↦ lv hk
  have fIdentity : ∀ k, AlgOfSize (G^[5] g) E.y (extra k) := by
    rintro (b | p | p | p | β | β | p | p)
    · exact algOfSize ((mulLePow_3 hG g).trans (hN 1 (by norm_num))) (hx b)
    · exact algOfSize (hN 1 (by norm_num)) (hu1 p.1 p.2)
    · exact algOfSize (hN 2 (by norm_num)) (hui p.1 p.2)
    · exact algOfSize (hN 2 (by norm_num)) (hdu p.1 p.2.1 p.2.2)
    · exact algOfSize (hN 4 (by norm_num)) (hJs β)
    · exact hJi β
    · exact algOfSize (hN 4 (by norm_num)) (hqs p)
    · exact hDegreeOfNeZero p
  have hcard : card (Fin (P.M + 1) ⊕ (B × Fin P.n) ⊕ (B × Fin P.n) ⊕ (Fin P.n × B × Fin P.n) ⊕ B ⊕
      B ⊕ (B × Fin P.n) ⊕ (B × Fin P.n)) ≤ G^[5] g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h8Impl : 8 ≤ G^[2] g := by
      have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := hG.2 (G g)
      change 8 ≤ G (G g)
      nlinarith
    have h2 : card B * P.n ≤ G^[2] g := hCBound_2.trans (lv (i := 1) (j := 2) (by norm_num))
    have h3 : P.n * (card B * P.n) ≤ G^[2] g :=
      (addLePow_177 hG (i := 1) (j := 2) (by norm_num) hn1 hCBound_2).2
    have h4 := (addLePow_177 hG (i := 2) (j := 3) (by norm_num) h8Impl (le_refl (G^[2] g))).2
    have h5 : P.M + 1 ≤ G^[2] g := hM.trans (lv (by norm_num))
    have h6Impl : card B ≤ G^[2] g := hB1.trans (lv (by norm_num))
    have h7 := hN 3 (by norm_num)
    omega
  refine ⟨comapBound_17 ∪ Finset.univ.image extra, unfoldInProof_3 ?_ (cardUnionLeAddLeAdd (unfoldInProof_3 (hN 2 (by norm_num)) hHalfPos)
    (univImage_38 extra fIdentity hcard)), ?_⟩
  · exact (addLePow_177 hG (i := 5) (j := 6) (by norm_num) le_rfl le_rfl).1.trans
      ((lv (by norm_num : 6 ≤ 99)).trans (hL.2 g))
  intro F _ _ z hz
  have hE : ∀ k, extra k ∈ z.A := fun k ↦
    hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ hE (.inl b)
  have hJA : ∀ β, P.matrixDet (u β) ∈ z.A := fun β ↦ hE (.inr (.inr (.inr (.inr (.inl β)))))
  have hMatrixDetIdentity_15 : ∀ β, (P.matrixDet (u β))⁻¹ ∈ z.A := fun β ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inl β))))))
  have hqA : ∀ p, q p ∈ z.A := fun p ↦ hE (.inr (.inr (.inr (.inr (.inr (.inr (.inl p)))))))
  have hExtra_2 : ∀ p, (q p)⁻¹ ∈ z.A := fun p ↦
    hE (.inr (.inr (.inr (.inr (.inr (.inr (.inr p)))))))
  have hx1 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
    intro b
    have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
      ext k
      fin_cases k
      · rfl
      · simp [P.x_zero, valuationEqOne]
    rw [logHeight₁_eq_logHeight, h]
    exact logHeight_comp_le _ _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hu2 : ∀ p : B × Fin P.n, logHeight₁ (z.val (u p.1 p.2)) ≤
      G (G g) * (finrank ℚ F + ((P.M + 1 : ℕ) : ℝ) * logHeight fun i ↦ z.val (P.x i)) := by
    intro p
    have h := hH F z (fun f hf ↦ hz f (Finset.mem_union_left _ hf)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    have hs : ∑ l, ht (z.val (P.x l)) ≤
        ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F) := by
      calc ∑ l, ht (z.val (P.x l))
          ≤ ∑ _l : Fin (P.M + 1), (logHeight fun i ↦ z.val (P.x i)) / finrank ℚ F :=
            Finset.sum_le_sum fun l _ ↦ div_le_div_of_nonneg_right (hx1 l) hd.le
        _ = _ := by simp
    have e1 : logHeight₁ (z.val (u p.1 p.2)) = ht (z.val (u p.1 p.2)) * finrank ℚ F := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [e1]
    calc ht (z.val (u p.1 p.2)) * finrank ℚ F
        ≤ G (G g) * (1 + ((P.M + 1 : ℕ) : ℝ) * ((logHeight fun i ↦ z.val (P.x i)) /
            finrank ℚ F)) * finrank ℚ F :=
          mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left (by linarith)
            (Nat.cast_nonneg _))) hd.le
      _ = _ := by field_simp
  have hL0Impl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hK : (P.n + card B * P.n * G (G g) * (P.M + 1)) * (g + 1) ≤ G^[6] g := by
    have h1 := (addLePow_177 hG (i := 2) (j := 3) (by norm_num)
      (hCBound_2.trans (lv (by norm_num : 1 ≤ 2))) (le_refl (G^[2] g))).2
    have h2 := (addLePow_177 hG (i := 3) (j := 4) (by norm_num) h1
      (hM.trans (lv (by norm_num : 1 ≤ 3)))).2
    have h3 := (addLePow_177 hG (i := 4) (j := 5) (by norm_num)
      (hn1.trans (lv (by norm_num : 1 ≤ 4))) h2).1
    have h4 := (addLePow_177 hG (i := 5) (j := 6) (by norm_num) h3
      (hg1.trans (lv (by norm_num : 1 ≤ 5)))).2
    exact h4
  have hcs : P.n + card B * P.n ≤ G^[6] g := by
    have := (addLePow_177 hG (i := 1) (j := 6) (by norm_num) hn1 hCBound_2).1
    exact this
  have hC : ∀ d, d + atSum G (G^[6] g) d ≤ G' (g + d) := by
    intro d
    have h1 : G^[6] g + d ≤ G^[7] (g + d) := (addLePow_177 hG (i := 6) (j := 7) (by norm_num)
      (powLeSize hG le_rfl (by omega)) (powLeSize hG (Nat.zero_le 6) (by omega))).1
    have h2 : G (G^[6] g + d) ≤ G^[8] (g + d) := by
      rw [Function.iterate_succ_apply']
      exact hG.1 h1
    have h3 := (addLePow_177 hG (i := 8) (j := 9) (by norm_num)
      (powLeSize hG (a := d) (Nat.zero_le 8) (by omega)) h2).1
    exact h3.trans ((powLeSize hG (by norm_num : 9 ≤ 99) le_rfl).trans (hL.2 _))
  rcases exceptionalLeLogHeight_5 hF P T hD u addSubmonoidInProof (G^[6] g) hcs
    (fun p ↦ boundedDegree (lv (by norm_num : 2 ≤ 6)) (hPb p)) hP0 z (fun t ↦ hxA _)
    (fun β i ↦ hE (.inr (.inl (β, i)))) (fun β i ↦ hE (.inr (.inr (.inl (β, i)))))
    (fun s β i ↦ hE (.inr (.inr (.inr (.inl (s, β, i))))))
    (fun β ↦ (eqOrNeInvZeroEq z (hJA β) (hMatrixDetIdentity_15 β) (hJImpl β)).1)
    (fun p ↦ (eqOrNeInvZeroEq z (hqA p) (hExtra_2 p) (realInProof_31 p)).1) with hex | hinImpl
  · refine Or.inl (exceptionalInProof ?_ hex)
    rw [← Function.iterate_succ_apply' G 6 g]
    exact (lv (by norm_num : 7 ≤ 99)).trans (hL.2 g)
  · refine Or.inr fun a b ↦ (hinImpl a b).trans ?_
    refine exceptionalLeErr _ _ (fun t ↦ hx1 _) hu2 (logHeight_nonneg _) hd.le (Nat.cast_nonneg _)
      (by norm_num) hL0Impl ?_ (by exact_mod_cast hC (finrank ℚ F))
    simp only [Fintype.card_fin, Fintype.card_prod]
    exact_mod_cast hK.trans (Nat.le_succ _)

end Arithmetic.V.EffectiveForm.HeightBounds
