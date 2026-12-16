module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition8

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private def matrixInProof_914 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if (j : ℕ) + 1 = N then -F.coeff i else if (i : ℕ) = j + 1 then 1 else 0

private theorem matrixIdentity_1175 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : (matrixInProof_914 F N).map φ = matrixInProof_914 (F.map φ) N := by
  ext i j
  simp only [matrixInProof_914, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

private theorem traceIdentity_104 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (m : ℕ) : (M.map φ ^ m).trace = φ ((M ^ m).trace) := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, Matrix.trace, Matrix.trace,
    map_sum]
  rfl

private def matrixMatrix_18 {R : Type*} [CommRing R] (F : Polynomial R) (N : ℕ) : R :=
  (Matrix.of fun i j : Fin N => (matrixInProof_914 F N ^ ((i : ℕ) + j)).trace).det

private theorem matrixMatrixIdentity_7 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : Polynomial R) (N : ℕ) : φ (matrixMatrix_18 F N) = matrixMatrix_18 (F.map φ) N := by
  rw [matrixMatrix_18, RingHom.map_det, matrixMatrix_18]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    ← matrixIdentity_1175, traceIdentity_104]

private theorem matrixIdentity_1118 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hvImpl : ∀ k, G.eval (v k) = 0) :
    Matrix.vandermonde v * matrixInProof_914 G N = Matrix.diagonal v * Matrix.vandermonde v := by
  ext k j
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simp only [Matrix.vandermonde_apply, matrixInProof_914, Matrix.of_apply]
  split_ifs with hj
  · have logHeightLeFinrank := hvImpl k
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hG.coeff_natDegree, hN,
      ← Fin.sum_univ_eq_sum_range (fun i => G.coeff i * v k ^ i)] at logHeightLeFinrank
    have hs : ∑ i : Fin N, v k ^ (i : ℕ) * -G.coeff i =
        -∑ i : Fin N, G.coeff i * v k ^ (i : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← pow_succ', hj]
    linear_combination -logHeightLeFinrank
  · have hAddLeN : (j : ℕ) + 1 < N := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ)     + 1, hAddLeN⟩]
    · simp [pow_succ']
    · intro b _ hb
      have hb' : (b : ℕ) ≠ j + 1 := fun   h => hb (Fin.ext h)
      simp [hb']
    · intro h
      exact absurd (Finset.mem_univ _)    h

private theorem matrixEqSum_30 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (v : Fin N → ℂ) (hvImpl : ∀ k, G.eval (v k) = 0)
    (hinj : Function.Injective v) (m : ℕ) :
    (matrixInProof_914 G N ^ m).trace = ∑ k, v k ^ m := by
  set V := Matrix.vandermonde v
  have hdetImpl : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 hinj)
  have hpowImpl : V * matrixInProof_914 G N ^ m = Matrix.diagonal v ^ m * V := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, matrixIdentity_1118 hG hN v hvImpl,
        ← mul_assoc, ← pow_succ]
  have hC : matrixInProof_914 G N ^ m = V⁻¹ * (Matrix.diagonal v ^ m * V) := by
    rw [← hpowImpl, ← mul_assoc, Matrix.nonsing_inv_mul _ hdetImpl, one_mul]
  rw [hC, Matrix.trace_mul_comm, mul_assoc, Matrix.mul_nonsing_inv _ hdetImpl, mul_one,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem matrixMatrixNeZero_2 {G : Polynomial ℂ} {N : ℕ} (hG : G.Monic)
    (hN : G.natDegree = N) (hsep : G.Separable) : matrixMatrix_18 G N ≠ 0 := by
  classical
  have hcard : G.roots.toFinset.card = N := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), ← hN]
    exact (IsAlgClosed.splits G).natDegree_eq_card_roots.symm
  let e := G.roots.toFinset.equivFin
  let v : Fin N → ℂ := fun k => (e.symm (Fin.cast hcard.symm k) : ℂ)
  have hinj : Function.Injective v := by
    intro a b hab
    have := Subtype.ext hab
    simpa using this
  have hvImpl : ∀ k, G.eval (v k) = 0 := by
    intro k
    have hk := (e.symm (Fin.cast hcard.symm k)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG.ne_zero] at hk
    exact hk
  have hmat : (Matrix.of fun i j : Fin N => (matrixInProof_914 G N ^ ((i : ℕ) + j)).trace) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_transpose_mul_vandermonde, Matrix.of_apply,
      matrixEqSum_30 hG hN v hvImpl hinj]
  have hV := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  rw [matrixMatrix_18, hmat, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hV hV


section Represents

variable {ι : Type} {d : ℕ}

private theorem polynomialIdentity_52 (H : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ)
    (y : ℂ) : mvPolynomialInProof_21 H s y = H.eval₂ (MvPolynomial.eval s) y := by
  rw [mvPolynomialInProof_21, Polynomial.eval_map]

private theorem evalIdentity_71 (𝒢 : CoordMvPolynomialSepEqnData ι d) (x : ι → ℂ) (c : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord c) = eval (𝒢.imLmEqReLm x) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]
    rfl

private theorem hEqZero_6 {F H : Polynomial (MvPolynomial (Fin d) ℂ)}
    {D : MvPolynomial (Fin d) ℂ} (hF : F.Monic) (hD : D ≠ 0)
    (hsep : ∀ s, eval s D ≠ 0 → (F.map (MvPolynomial.eval s)).Separable)
    (hdegImpl : H.natDegree < F.natDegree)
    (hH : ∀ s, eval s D ≠ 0 → ∀ y, mvPolynomialInProof_21 F s y = 0 → mvPolynomialInProof_21 H s y = 0) : H = 0 := by
  classical
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero]
  have hmul : D * H.coeff j = 0 := by
    apply MvPolynomial.funext
    intro s
    rw [map_mul, map_zero]
    by_cases hs : eval s D = 0
    · rw [hs, zero_mul]
    have monicInProof_33 : (F.map (MvPolynomial.eval s)).Monic := hF.map _
    have hcard : (F.map (MvPolynomial.eval s)).roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep s hs)),
        ← hF.natDegree_map (MvPolynomial.eval s)]
      exact (IsAlgClosed.splits _).natDegree_eq_card_roots.symm
    have hzeroImpl : H.map (MvPolynomial.eval s) = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
        (F.map (MvPolynomial.eval s)).roots.toFinset
      · intro y hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots monicInProof_33.ne_zero, Polynomial.IsRoot.def] at hy
        exact hH s hs y hy
      · rw [hcard]
        exact Polynomial.natDegree_map_le.trans_lt hdegImpl
    have := congrArg (fun p => Polynomial.coeff p j) hzeroImpl
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    rw [this, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left hD

variable {L : Type*} [Field L] [Algebra (MvPolynomial (Fin d) ℂ) L]

private def IdealSpanCondition (P : Ideal (MvPolynomial ι ℂ)) (𝒢 : CoordMvPolynomialSepEqnData ι d) (ℓ z : L)
    (v : (ι → ℂ) → ℂ) : Prop :=
  ∃ (H : Polynomial (MvPolynomial (Fin d) ℂ)) (m : ℕ),
    z * algebraMap _ L 𝒢.metricStrictBound ^ m = Polynomial.aeval ℓ H ∧
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      mvPolynomialInProof_21 H (𝒢.imLmEqReLm x) (eval x 𝒢.sep) = eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ m * v x

variable {P : Ideal (MvPolynomial ι ℂ)} {𝒢 : CoordMvPolynomialSepEqnData ι d} {ℓ : L}

private theorem IdealSpanCondition.congr {z z' : L} {v v' : (ι → ℂ) → ℂ} (hz : IdealSpanCondition P 𝒢 ℓ z v)
    (he : z = z') (hvImpl : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → v x = v' x) :
    IdealSpanCondition P 𝒢 ℓ z' v' := by
  obtain ⟨H, m, e, p⟩ := hz
  exact ⟨H, m, he ▸ e, fun x hx hD => by rw [p x hx hD, hvImpl x hx hD]⟩

private theorem IdealSpanCondition.add {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : IdealSpanCondition P 𝒢 ℓ z₁ v₁) (h₂ : IdealSpanCondition P 𝒢 ℓ z₂ v₂) :
    IdealSpanCondition P 𝒢 ℓ (z₁ + z₂) (fun x => v₁ x + v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * Polynomial.C (𝒢.metricStrictBound ^ m₂) + H₂ * Polynomial.C (𝒢.metricStrictBound ^ m₁), m₁ + m₂, ?_, ?_⟩
  · simp only [map_add, map_mul, Polynomial.aeval_C, map_pow, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [polynomialIdentity_52, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, map_pow] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem IdealSpanCondition.mul {z₁ z₂ : L} {v₁ v₂ : (ι → ℂ) → ℂ}
    (h₁ : IdealSpanCondition P 𝒢 ℓ z₁ v₁) (h₂ : IdealSpanCondition P 𝒢 ℓ z₂ v₂) :
    IdealSpanCondition P 𝒢 ℓ (z₁ * z₂) (fun x => v₁ x * v₂ x) := by
  obtain ⟨H₁, m₁, e₁, p₁⟩ := h₁
  obtain ⟨H₂, m₂, e₂, p₂⟩ := h₂
  refine ⟨H₁ * H₂, m₁ + m₂, ?_, ?_⟩
  · rw [map_mul, ← e₁, ← e₂]
    ring
  · intro x hx hD
    have q₁ := p₁ x hx hD
    have q₂ := p₂ x hx hD
    simp only [polynomialIdentity_52, Polynomial.eval₂_mul] at q₁ q₂ ⊢
    rw [q₁, q₂]
    ring

private theorem IdealSpanCondition.existsCharZeroIsAlgClosed {z : L} {v : (ι → ℂ) → ℂ} (h : IdealSpanCondition P 𝒢 ℓ z v) :
    IdealSpanCondition P 𝒢 ℓ (-z) (fun x => -v x) := by
  obtain ⟨H, m, e, p⟩ := h
  refine ⟨-H, m, by rw [map_neg, ← e]; ring, fun x hx hD => ?_⟩
  have q := p x hx hD
  simp only [polynomialIdentity_52, Polynomial.eval₂_neg] at q ⊢
  rw [q]
  ring

private theorem IdealSpanCondition.algebraMapGtEval (c : MvPolynomial (Fin d) ℂ) :
    IdealSpanCondition P 𝒢 ℓ (algebraMap _ L c) (fun x => eval (𝒢.imLmEqReLm x) c) :=
  ⟨Polynomial.C c, 0, by simp, fun x _ _ => by simp [polynomialIdentity_52]⟩

private theorem IdealSpanCondition.aeval {z : L} {v : (ι → ℂ) → ℂ} (hz : IdealSpanCondition P 𝒢 ℓ z v)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    IdealSpanCondition P 𝒢 ℓ (Polynomial.aeval z E) (fun x => mvPolynomialInProof_21 E (𝒢.imLmEqReLm x) (v x)) := by
  refine Polynomial.induction_on E (fun a => ?_) (fun p q hp hq => ?_) (fun n a ih => ?_)
  · exact (IdealSpanCondition.algebraMapGtEval a).congr (by simp) (fun x _ _ => by simp [polynomialIdentity_52])
  · exact (hp.add hq).congr (by simp) (fun x _ _ => by simp [polynomialIdentity_52])
  · exact (ih.mul hz).congr (by simp [pow_succ, mul_assoc])
      (fun x _ _ => by simp [polynomialIdentity_52, pow_succ, mul_assoc])

private theorem IdealSpanCondition.aEqZero {h : MvPolynomial ι ℂ} (hpres : 𝒢.EqnMonicCondition P h)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L))
    (oneLeExpExp : Polynomial.aeval ℓ 𝒢.eqn = 0) {z : L} {v : (ι → ℂ) → ℂ}
    (hz : IdealSpanCondition P 𝒢 ℓ z v)
    (hvImpl : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → v x = 0) : z = 0 := by
  obtain ⟨hmonImpl, hirr, hD0, -, -, hF, -, hlift, hsep⟩ := hpres
  obtain ⟨H, m, e, p⟩ := hz
  have hdegImpl : 𝒢.eqn ≠ 1 := fun h1 => hirr.not_isUnit (by rw [h1]; exact isUnit_one)
  have hr : H %ₘ 𝒢.eqn = 0 := by
    refine hEqZero_6 hmonImpl hD0 hsep
      (Polynomial.natDegree_modByMonic_lt H hmonImpl hdegImpl) fun s hs y hy => ?_
    obtain ⟨x, hx, hcx, hsx⟩ := hlift s y hs hy
    have hDx : eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 := hcx ▸ hs
    have hH := p x hx hDx
    rw [hvImpl x hx hDx, mul_zero, hcx, hsx] at hH
    rw [Polynomial.modByMonic_eq_sub_mul_div H 𝒢.eqn]
    simp only [polynomialIdentity_52, Polynomial.eval₂_sub, Polynomial.eval₂_mul] at hH hy ⊢
    rw [hH, hy]
    ring
  have hH : Polynomial.aeval ℓ H = 0 := by
    rw [← Polynomial.modByMonic_add_div H 𝒢.eqn, hr, map_add, map_mul, oneLeExpExp]
    simp
  rw [hH] at e
  exact (mul_eq_zero.1 e).resolve_right (pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hD0))

private theorem IdealSpanCondition.valueEqZero_129
    (hF : ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 𝒢.eqn (𝒢.imLmEqReLm x) (eval x 𝒢.sep) = 0)
    (hkerImpl : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v : (ι → ℂ) → ℂ} (hz : IdealSpanCondition P 𝒢 ℓ z v) (h0 : z = 0) :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → v x = 0 := by
  obtain ⟨H, m, e, p⟩ := hz
  rw [h0, zero_mul] at e
  obtain ⟨Q, rfl⟩ := hkerImpl H e.symm
  intro x hx hD
  have q := p x hx hD
  have hstalk := hF x hx
  rw [polynomialIdentity_52] at hstalk
  rw [polynomialIdentity_52, Polynomial.eval₂_mul, hstalk, zero_mul] at q
  exact (mul_eq_zero.1 q.symm).resolve_left (pow_ne_zero _ hD)

private theorem IdealSpanCondition.zeroLocusEval_3
    (hF : ∀ x ∈ zeroLocus ℂ P, mvPolynomialInProof_21 𝒢.eqn (𝒢.imLmEqReLm x) (eval x 𝒢.sep) = 0)
    (hkerImpl : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ), Polynomial.aeval ℓ H = 0 → 𝒢.eqn ∣ H)
    {z : L} {v v' : (ι → ℂ) → ℂ} (hz : IdealSpanCondition P 𝒢 ℓ z v) (hz' : IdealSpanCondition P 𝒢 ℓ z v') :
    ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → v x = v' x := by
  intro x hx hD
  have := (hz.add hz'.existsCharZeroIsAlgClosed).valueEqZero_129 hF hkerImpl (add_neg_cancel z) x hx hD
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

private def graphMorphismToAffineSpace (𝒢 : CoordMvPolynomialSepEqnData ι d) (ℓ : L) : MvPolynomial ι ℂ →+* L :=
  eval₂Hom ((algebraMap (MvPolynomial (Fin d) ℂ) L).comp MvPolynomial.C)
    fun i => Polynomial.aeval ℓ (𝒢.polynomialMvPolynomial_4 i) * (algebraMap _ L 𝒢.metricStrictBound)⁻¹

private theorem graphMorphismToAffineSpaceGtEval (hD : algebraMap _ L 𝒢.metricStrictBound ≠ 0)
    (hnum : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → ∀ i,
      eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound * x i = mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm x) (eval x 𝒢.sep))
    (f : MvPolynomial ι ℂ) : IdealSpanCondition P 𝒢 ℓ (graphMorphismToAffineSpace 𝒢 ℓ f) (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    exact (IdealSpanCondition.algebraMapGtEval (MvPolynomial.C a)).congr (by simp [graphMorphismToAffineSpace])
      (fun x _ _ => by simp)
  | add p q hp hq => exact (hp.add hq).congr (by simp) (fun x _ _ => by simp)
  | mul_X p i hp =>
    have hX : IdealSpanCondition P 𝒢 ℓ (graphMorphismToAffineSpace 𝒢 ℓ (X i)) (fun x => x i) :=
      ⟨𝒢.polynomialMvPolynomial_4 i, 1, by simp [graphMorphismToAffineSpace, hD], fun x hx hDx => by
        rw [pow_one]; exact (hnum x hx hDx i).symm⟩
    exact (hp.mul hX).congr (by simp) (fun x _ _ => by simp)

end Represents


private theorem evalIdentity_229 {ι : Type} {d : ℕ} (𝒢 : CoordMvPolynomialSepEqnData ι d) (x : ι → ℂ)
    (H : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (H.eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep) =
      mvPolynomialInProof_21 H (𝒢.imLmEqReLm x) (eval x 𝒢.sep) := by
  have hc : (MvPolynomial.eval x).comp (aeval 𝒢.coord).toRingHom =
      MvPolynomial.eval (𝒢.imLmEqReLm x) :=
    RingHom.ext fun c => evalIdentity_71 𝒢 x c
  rw [polynomialIdentity_52, Polynomial.hom_eval₂, hc]

private theorem mvPolynomialIdentity_162 {R k : Type*} [CommRing R] [Field k] (φ : R →+* k)
    (q : Polynomial R) (a b : R) (hb : φ b ≠ 0) :
    φ (∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j * a ^ j * b ^ (q.natDegree - j)) =
      φ b ^ q.natDegree * (q.map φ).eval (φ a / φ b) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hAddLeN : j ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hpowImpl : φ b ^ q.natDegree = φ b ^ (q.natDegree - j) * φ b ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hAddLeN]
  rw [map_mul, map_mul, map_pow, map_pow, div_pow, hpowImpl]
  field_simp

private theorem evalIdentity_394 {ι : Type} [Fintype ι]
    {P : Ideal (MvPolynomial ι ℂ)} {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : CoordMvPolynomialSepEqnData ι d}
    (hP : P.IsPrime) (hpres : 𝒢.EqnMonicCondition P h)
    {K L : Type*} [Field K] [Algebra (MvPolynomial (Fin d) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin d) ℂ) K] [Field L] [Algebra K L]
    [Algebra (MvPolynomial (Fin d) ℂ) L] [IsScalarTower (MvPolynomial (Fin d) ℂ) K L]
    [Algebra.IsSeparable K L] (pb : PowerBasis K L)
    (hminImpl : minpoly K pb.gen = 𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ) K))
    {q : Polynomial (MvPolynomial ι ℂ)} {w : (ι → ℂ) → ℂ} {A B : MvPolynomial ι ℂ}
    (hq : q.Monic)
    (hqw : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      (q.map (MvPolynomial.eval x)).eval (w x) = 0) (hB : B ∉ P)
    (hBA : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → eval x B * w x = eval x A) :
    ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 →
      eval x B ≠ 0 → eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ^ k * w x = eval x A' := by
  have : Module.Finite K L := pb.finite
  have hValuationBound_5 := hpres
  obtain ⟨hmonImpl, -, hD0, hind, hint, hF, hnum, -, hsep⟩ := hValuationBound_5
  have hDerivationEqAeval : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound ≠ 0 → ∀ i,
      eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound * x i = mvPolynomialInProof_21 (𝒢.polynomialMvPolynomial_4 i) (𝒢.imLmEqReLm x) (eval x 𝒢.sep) :=
    fun x hx hD => (hnum x hx hD).2
  have hInjectiveEqAlgebraMap := IsFractionRing.injective (MvPolynomial (Fin d) ℂ) K
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin d) ℂ) L) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) ℂ) K L]
    exact (algebraMap K L).injective.comp hInjectiveEqAlgebraMap
  have hDL : algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.metricStrictBound ≠ 0 := (map_ne_zero_iff _ hinj).2 hD0
  have oneLeExpExp : Polynomial.aeval pb.gen 𝒢.eqn = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, ← hminImpl, minpoly.aeval]
  have hkerImpl : ∀ H : Polynomial (MvPolynomial (Fin d) ℂ),
      Polynomial.aeval pb.gen H = 0 → 𝒢.eqn ∣ H := by
    intro H hH
    have h1 : 𝒢.eqn.map (algebraMap _ K) ∣ H.map (algebraMap _ K) := by
      rw [← hminImpl]
      exact minpoly.dvd K pb.gen (by rw [Polynomial.aeval_map_algebraMap]; exact hH)
    have h2 : (H %ₘ 𝒢.eqn).map (algebraMap _ K) = 0 := by
      rw [Polynomial.map_modByMonic _ hmonImpl]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd (hmonImpl.map _)).2 h1
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hmonImpl).1
      (Polynomial.map_injective _ hInjectiveEqAlgebraMap (by rw [h2, Polynomial.map_zero]))
  have rep : ∀ f, IdealSpanCondition P 𝒢 pb.gen (graphMorphismToAffineSpace 𝒢 pb.gen f) (fun x => eval x f) :=
    graphMorphismToAffineSpaceGtEval hDL hDerivationEqAeval
  have hGraphMorphismToAffineSpaceDistinct : graphMorphismToAffineSpace 𝒢 pb.gen B ≠ 0 := by
    intro h0
    have hvan := (rep B).valueEqZero_129 hF hkerImpl h0
    have := hP
    have hmem : B * aeval 𝒢.coord 𝒢.metricStrictBound ∈ P := by
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      show eval x (B * aeval 𝒢.coord 𝒢.metricStrictBound) = 0
      rw [map_mul, evalIdentity_71]
      by_cases hD : eval (𝒢.imLmEqReLm x) 𝒢.metricStrictBound = 0
      · rw [hD, mul_zero]
      · rw [hvan x hx hD, zero_mul]
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hB h1
    · exact hind 𝒢.metricStrictBound hD0 h1
  have hIsIntegralEqBy_33 : ∀ f, IsIntegral (MvPolynomial (Fin d) ℂ) (graphMorphismToAffineSpace 𝒢 pb.gen f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a =>
      have hC : graphMorphismToAffineSpace 𝒢 pb.gen (MvPolynomial.C a) =
          algebraMap (MvPolynomial (Fin d) ℂ) L (MvPolynomial.C a) := by
        simp [graphMorphismToAffineSpace]
      rw [hC]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain ⟨E, rEPred_3, hE⟩ := hint i
      refine ⟨E, rEPred_3, ?_⟩
      rw [← Polynomial.aeval_def]
      exact ((rep (X i)).aeval E).aEqZero hpres hinj oneLeExpExp (fun x hx _ => by simpa using hE x hx)
  set z := graphMorphismToAffineSpace 𝒢 pb.gen A / graphMorphismToAffineSpace 𝒢 pb.gen B with hz
  have hzint : IsIntegral (MvPolynomial (Fin d) ℂ) z := by
    have hgB := (rep ((∑ j ∈ Finset.range (q.natDegree + 1),
        q.coeff j * A ^ j * B ^ (q.natDegree - j)) * B)).aEqZero hpres hinj oneLeExpExp
      fun x hx hD => by
        show eval x (_ * B) = 0
        by_cases hordle : eval x B = 0
        · rw [map_mul, hordle, mul_zero]
        · rw [map_mul, mvPolynomialIdentity_162 (MvPolynomial.eval x) q A B hordle]
          have hw : eval x A / eval x B = w x := by
            rw [← hBA x hx hD]
            field_simp
          rw [hw, hqw x hx hD, mul_zero, zero_mul]
    rw [map_mul] at hgB
    have hg := (mul_eq_zero.1 hgB).resolve_right hGraphMorphismToAffineSpaceDistinct
    rw [mvPolynomialIdentity_162 (graphMorphismToAffineSpace 𝒢 pb.gen) q A B hGraphMorphismToAffineSpaceDistinct] at hg
    have hqz := (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ hGraphMorphismToAffineSpaceDistinct)
    let Φ' : MvPolynomial ι ℂ →+* integralClosure (MvPolynomial (Fin d) ℂ) L :=
      (graphMorphismToAffineSpace 𝒢 pb.gen).codRestrict (integralClosure (MvPolynomial (Fin d) ℂ) L) hIsIntegralEqBy_33
    have hz' : IsIntegral (integralClosure (MvPolynomial (Fin d) ℂ) L) z := by
      refine ⟨q.map Φ', hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      rw [Polynomial.eval_map] at hqz
      exact hqz
    exact isIntegral_trans z hz'
  have hgen : IsIntegral (MvPolynomial (Fin d) ℂ) pb.gen :=
    ⟨𝒢.eqn, hmonImpl, by rw [← Polynomial.aeval_def]; exact oneLeExpExp⟩
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin K (B := pb) hgen hzint
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨H₀, memSpanPair⟩ := hmem
  change Polynomial.aeval pb.gen H₀ = _ at memSpanPair
  have hdim : pb.dim = 𝒢.eqn.natDegree := by
    rw [← pb.natDegree_minpoly, hminImpl, hmonImpl.natDegree_map]
  have hleft : Algebra.leftMulMatrix pb.basis pb.gen =
      (matrixInProof_914 𝒢.eqn pb.dim).map (algebraMap _ K) := by
    rw [PowerBasis.leftMulMatrix, pb.minpolyGen_eq, hminImpl]
    ext i j
    simp only [matrixInProof_914, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
    split_ifs <;> simp
  have hdisc : Algebra.discr K pb.basis = algebraMap _ K (matrixMatrix_18 𝒢.eqn pb.dim) := by
    rw [Algebra.discr_def, matrixMatrix_18, RingHom.map_det]
    congr 1
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, pb.basis_eq_pow i, pb.basis_eq_pow j, ← pow_add,
      Algebra.trace_eq_matrix_trace pb.basis, map_pow, hleft, traceIdentity_104]
  have hδ : ∀ s, eval s 𝒢.metricStrictBound ≠ 0 → eval s (matrixMatrix_18 𝒢.eqn pb.dim) ≠ 0 := by
    intro s hs
    rw [matrixMatrixIdentity_7]
    exact matrixMatrixNeZero_2 (hmonImpl.map _) (by rw [hmonImpl.natDegree_map, hdim]) (hsep s hs)
  have hradImpl : 𝒢.metricStrictBound ∈ (Ideal.span {matrixMatrix_18 𝒢.eqn pb.dim}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro s hs
    rw [MvPolynomial.mem_zeroLocus_iff] at hs
    by_contra hDs
    exact hδ s hDs (hs _ (Ideal.mem_span_singleton_self _))
  obtain ⟨k, hk⟩ := hradImpl
  obtain ⟨E, hE⟩ := Ideal.mem_span_singleton'.1 hk
  have hz' : z * algebraMap (MvPolynomial (Fin d) ℂ) L 𝒢.metricStrictBound ^ k =
      Polynomial.aeval pb.gen (Polynomial.C E * H₀) := by
    rw [map_mul, Polynomial.aeval_C, memSpanPair, hdisc, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, ← map_pow, ← hE, map_mul]
    ring
  refine ⟨(Polynomial.C E * H₀).eval₂ (aeval 𝒢.coord).toRingHom 𝒢.sep, k,
    fun x hx hD hordle => ?_⟩
  have r₁ := (rep B).mul (⟨Polynomial.C E * H₀, 0, by simp, fun x _ _ => by simp⟩ :
    IdealSpanCondition P 𝒢 pb.gen (Polynomial.aeval pb.gen (Polynomial.C E * H₀))
      (fun x => mvPolynomialInProof_21 (Polynomial.C E * H₀) (𝒢.imLmEqReLm x) (eval x 𝒢.sep)))
  have r₂ := (rep A).mul (IdealSpanCondition.algebraMapGtEval (P := P) (ℓ := pb.gen) (𝒢.metricStrictBound ^ k))
  have heq : graphMorphismToAffineSpace 𝒢 pb.gen B * Polynomial.aeval pb.gen (Polynomial.C E * H₀) =
      graphMorphismToAffineSpace 𝒢 pb.gen A * algebraMap (MvPolynomial (Fin d) ℂ) L (𝒢.metricStrictBound ^ k) := by
    rw [← hz', map_pow, hz]
    field_simp
  have hxe := IdealSpanCondition.zeroLocusEval_3 hF hkerImpl r₁ (r₂.congr heq.symm (fun _ _ _ => rfl)) x hx hD
  rw [evalIdentity_229]
  apply mul_left_cancel₀ hordle
  rw [hxe, map_pow, ← hBA x hx hD]
  ring

theorem hpresIrreducible : IdealMvPolynomialCondition_36 := by
  intro ι _ P h d 𝒢 hP hpres q w A B hq hqw hB hBA
  have iteratedDerivInProof_2 : Irreducible (𝒢.eqn.map (algebraMap (MvPolynomial (Fin d) ℂ)
      (FractionRing (MvPolynomial (Fin d) ℂ)))) :=
    (hpres.1.irreducible_iff_irreducible_map_fraction_map).1 hpres.2.1
  have := Fact.mk iteratedDerivInProof_2
  have : Module.Finite (FractionRing (MvPolynomial (Fin d) ℂ)) (AdjoinRoot (𝒢.eqn.map
      (algebraMap (MvPolynomial (Fin d) ℂ) (FractionRing (MvPolynomial (Fin d) ℂ))))) :=
    (AdjoinRoot.powerBasis iteratedDerivInProof_2.ne_zero).finite
  refine evalIdentity_394 hP hpres (AdjoinRoot.powerBasis iteratedDerivInProof_2.ne_zero) ?_
    hq hqw hB hBA
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root iteratedDerivInProof_2.ne_zero,
    (hpres.1.map _).leadingCoeff]
  simp

end Arithmetic.AbelianHeights
