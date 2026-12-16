import P.SmallPlaneModels.PlaneModelReduction.OverModel

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

section Degrees
variable {F : Type} [Field F]

private def IntermediateFieldFiniteDimensional (x : subringInProof_4 F) (d : ℤ) : Prop := ∀ m ∈ x.support, ((m.sum fun _ e => e : ℕ) : ℤ) ≤ d

private lemma subringInProof_245 (d : ℤ) : IntermediateFieldFiniteDimensional (0 : subringInProof_4 F) d := by simp [IntermediateFieldFiniteDimensional]

private lemma IntermediateFieldFiniteDimensional.mono {x : subringInProof_4 F} {d e : ℤ} (h : IntermediateFieldFiniteDimensional x d) (hde : d ≤ e) : IntermediateFieldFiniteDimensional x e :=
  fun m hm => (h m hm).trans hde

private lemma IntermediateFieldFiniteDimensional.add {x y : subringInProof_4 F} {d : ℤ} (hx : IntermediateFieldFiniteDimensional x d) (hy : IntermediateFieldFiniteDimensional y d) : IntermediateFieldFiniteDimensional (x + y) d :=
  fun m hm => (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hx m) (hy m)

private lemma IntermediateFieldFiniteDimensional.existsCharZeroIsAlgClosed {x : subringInProof_4 F} {d : ℤ} (hx : IntermediateFieldFiniteDimensional x d) : IntermediateFieldFiniteDimensional (-x) d := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hx m hm

private lemma sumMembership_49 {ι : Type*} (s : Finset ι) (f : ι → subringInProof_4 F) {d : ℤ}
    (h : ∀ k ∈ s, IntermediateFieldFiniteDimensional (f k) d) :
    IntermediateFieldFiniteDimensional (∑ k ∈ s, f k) d :=
  Finset.sum_induction f (fun x => IntermediateFieldFiniteDimensional x d) (fun _ _ hx hy => hx.add hy) (subringInProof_245 d) h

private lemma IntermediateFieldFiniteDimensional.mul {x y : subringInProof_4 F} {d e : ℤ} (hx : IntermediateFieldFiniteDimensional x d) (hy : IntermediateFieldFiniteDimensional y e) :
    IntermediateFieldFiniteDimensional (x * y) (d + e) := by
  classical
  intro m hm
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul x y hm)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [Nat.cast_add]
  exact add_le_add (hx p hp) (hy q hq)

private lemma subringInProof_278 : IntermediateFieldFiniteDimensional (1 : subringInProof_4 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private lemma prodMemSum_8 {ι : Type*} (s : Finset ι) (f : ι → subringInProof_4 F) (d : ι → ℤ)
    (h : ∀ k ∈ s, IntermediateFieldFiniteDimensional (f k) (d k)) : IntermediateFieldFiniteDimensional (∏ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subringInProof_278
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma mvPolynomialMemSupportIff_3 {x : subringInProof_4 F} {n : ℕ} (h : x.IsHomogeneous n) : IntermediateFieldFiniteDimensional x n := by
  intro m hm
  have := h (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.weight_apply] at this
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
  exact_mod_cast this.le

private lemma totalDegreeLeN_2 {x : subringInProof_4 F} {n : ℕ} (h : IntermediateFieldFiniteDimensional x n) : x.totalDegree ≤ n :=
  Finset.sup_le fun m hm => by exact_mod_cast h m hm

end Degrees

section htsInProof_4
variable {F : Type} [Field F] {n : ℕ}

private lemma mvPolynomialSubring_5 (c : F) : IntermediateFieldFiniteDimensional (MvPolynomial.C c : subringInProof_4 F) 0 := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

private def ArithmeticPlaneModelCondition (a : ℕ) (w : ℤ) (E : Matrix (Fin n) (Fin n) (subringInProof_4 F)) : Prop :=
  ∀ i j : Fin n, IntermediateFieldFiniteDimensional (E i j) (w + a * (j : ℕ) - a * (i : ℕ))

private lemma matrixSubring_20 (a : ℕ) : ArithmeticPlaneModelCondition a 0 (1 : Matrix (Fin n) (Fin n) (subringInProof_4 F)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; exact subringInProof_278.mono (le_of_eq (by ring))
  · exact subringInProof_245 _

private lemma ArithmeticPlaneModelCondition.mul {a : ℕ} {w v : ℤ} {E E' : Matrix (Fin n) (Fin n) (subringInProof_4 F)} (hE : ArithmeticPlaneModelCondition a w E)
    (hEImpl : ArithmeticPlaneModelCondition a v E') : ArithmeticPlaneModelCondition a (w + v) (E * E') := by
  intro i j
  rw [Matrix.mul_apply]
  exact sumMembership_49 _ _ fun k _ => ((hE i k).mul (hEImpl k j)).mono (le_of_eq (by ring))

private lemma ArithmeticPlaneModelCondition.pow {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (subringInProof_4 F)} (hE : ArithmeticPlaneModelCondition a w E)
    (k : ℕ) :
    ArithmeticPlaneModelCondition a (k * w) (E ^ k) := by
  induction k with
  | zero => simpa using matrixSubring_20 (F := F) (n := n) a
  | succ k ih =>
    rw [pow_succ]
    have := ih.mul hE
    convert this using 2
    push_cast; ring

private lemma ArithmeticPlaneModelCondition.smul {a : ℕ} {w v : ℤ} {c : subringInProof_4 F} {E : Matrix (Fin n) (Fin n) (subringInProof_4 F)}
    (hc : IntermediateFieldFiniteDimensional c v)
    (hE : ArithmeticPlaneModelCondition a w E) : ArithmeticPlaneModelCondition a (v + w) (c • E) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact (hc.mul (hE i j)).mono (le_of_eq (by ring))

private lemma sumMembership_56 {ι : Type*} (s : Finset ι) (f : ι → Matrix (Fin n) (Fin n) (subringInProof_4 F))
    {a : ℕ} {w : ℤ}
    (h : ∀ k ∈ s, ArithmeticPlaneModelCondition a w (f k)) : ArithmeticPlaneModelCondition a w (∑ k ∈ s, f k) := by
  intro i j
  rw [Matrix.sum_apply]
  exact sumMembership_49 _ _ fun k hk => h k hk i j

private lemma aevalInProof_32 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (subringInProof_4 F)} (hE : ArithmeticPlaneModelCondition a a E)
    (H : (subringInProof_4 F)[X])
    (hH : ∀ k, IntermediateFieldFiniteDimensional (H.coeff k) (w - a * k)) : ArithmeticPlaneModelCondition a w (aeval E H) := by
  rw [aeval_eq_sum_range]
  refine sumMembership_56 _ _ fun k _ => ?_
  have := ArithmeticPlaneModelCondition.smul (hH k) (hE.pow k)
  convert this using 1
  ring

private lemma detInProof_8 {a : ℕ} {w : ℤ} {E : Matrix (Fin n) (Fin n) (subringInProof_4 F)} (hE : ArithmeticPlaneModelCondition a w E) :
    IntermediateFieldFiniteDimensional E.det (n * w) := by
  rw [Matrix.det_apply]
  refine sumMembership_49 _ _ fun σ _ => ?_
  have hprodImpl : IntermediateFieldFiniteDimensional (∏ i, E (σ i) i) (n * w) := by
    have := prodMemSum_8 Finset.univ (fun i => E (σ i) i)
      (fun i => w + a * ((i : Fin n) : ℕ) - a * ((σ i : Fin n) : ℕ)) fun i _ => hE (σ i) i
    convert this using 1
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin n => (a : ℤ) * ((i : Fin n) : ℕ))]
    simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact hprodImpl.existsCharZeroIsAlgClosed

private def matrixNatDegree_2 {R : Type*} [CommRing R] (G : R[X]) :
    Matrix (Fin G.natDegree) (Fin G.natDegree) R :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ G).coeff i

private lemma leftMulMatrixIdentity_2 {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.root G) =
        matrixNatDegree_2 G := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen,
      ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hG _ i).trans
      (by rw [AdjoinRoot.modByMonicHom_mk]; rfl)

private lemma normEqAeval {R : Type*} [CommRing R] {G : R[X]} (hG : G.Monic) (H : R[X]) :
    Algebra.norm R (AdjoinRoot.mk G H) = (aeval (matrixNatDegree_2 G) H).det := by
  rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG).basis, ← AdjoinRoot.aeval_eq,
      ← aeval_algHom_apply,
    leftMulMatrixIdentity_2 hG]
  rfl

end htsInProof_4

section Resultant
variable {F : Type} [Field F]

private lemma natDegreeIdentity_13 {R : Type*} [CommRing R] [Nontrivial R] {G : R[X]}
    (hG : G.Monic) :
    X ^ G.natDegree %ₘ G = X ^ G.natDegree - G := by
  have hX : (X ^ G.natDegree : R[X]).degree = G.degree := by
    rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]
  have hlt := degree_sub_lt_left hX (monic_X_pow _).ne_zero
      (by rw [leadingCoeff_X_pow, hG.leadingCoeff])
  rw [hX] at hlt
  calc X ^ G.natDegree %ₘ G = (X ^ G.natDegree - G) %ₘ G := by
        rw [sub_modByMonic, modByMonic_self hG, sub_zero]
    _ = X ^ G.natDegree - G := (modByMonic_eq_self_iff hG).2 hlt

private lemma matrixOfApply_11 {G : (subringInProof_4 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
        ArithmeticPlaneModelCondition a a (matrixNatDegree_2 G) := by
  intro i j
  simp only [matrixNatDegree_2, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_ge ((j : ℕ) + 1) G.natDegree with h | h
  · rw [(modByMonic_eq_self_iff hG).2
        (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]; exact_mod_cast h),
      coeff_X_pow]
    split_ifs with hij
    · have e : (((i : ℕ) : ℤ)) = ((j : ℕ) : ℤ) + 1 := by exact_mod_cast hij
      exact subringInProof_278.mono (le_of_eq (by rw [e]; ring))
    · exact subringInProof_245 _
  · have hAddLeN : (j : ℕ) + 1 = G.natDegree := by omega
    rw [hAddLeN, natDegreeIdentity_13 hG, coeff_sub,             coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi),
        zero_sub]
    refine (mvPolynomialMemSupportIff_3 (hom i hi.le)).existsCharZeroIsAlgClosed.mono     (le_of_eq ?_)
    have e1 : (((G.natDegree - (i : ℕ) : ℕ)) : ℤ)   = (G.natDegree : ℤ) - (i : ℕ) := by omega
    have e2 : (G.natDegree : ℤ) = ((j : ℕ) : ℤ)     + 1 := by exact_mod_cast hAddLeN.symm
    rw [Nat.cast_mul, e1, e2]
    ring

private lemma finrankBoundLeNatDegree {G : (subringInProof_4 F)[X]} {a : ℕ} (hG : G.Monic)
    (hom : ∀ k ≤ G.natDegree, (G.coeff k).IsHomogeneous (a * (G.natDegree - k))) :
    (finrankBound G (derivative G)).totalDegree ≤ G.natDegree * (a * (G.natDegree - 1)) := by
  have hD : ∀ k : ℕ, IntermediateFieldFiniteDimensional ((derivative G).coeff k)
      (((a * (G.natDegree - 1) : ℕ) : ℤ) - a * k) := by
    intro k
    rw [coeff_derivative]
    rcases Nat.lt_or_ge k G.natDegree with hk | hk
    · have hc : ((k : subringInProof_4 F) + 1) = MvPolynomial.C ((k : F) + 1) := by simp
      rw [hc]
      refine ((mvPolynomialMemSupportIff_3 (hom (k + 1) hk)).mul (mvPolynomialSubring_5 _)).mono              (le_of_eq ?_)
      have e1 : (((G.natDegree - (k + 1) : ℕ)) : ℤ) = (G.natDegree : ℤ)     - k - 1 := by omega
      have e2 : (((G.natDegree - 1 : ℕ)) : ℤ) = (G.natDegree : ℤ) - 1 :=    by omega
      rw [Nat.cast_mul, Nat.cast_mul, e1, e2]
      ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < k + 1), zero_mul]
      exact subringInProof_245 _
  have := detInProof_8 (aevalInProof_32 (matrixOfApply_11 hG hom) _ hD)
  rw [finrankBound, normEqAeval hG]
  exact totalDegreeLeN_2 (by rw [Nat.cast_mul]; exact this)

private lemma normIdentity_29 {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {G : R[X]}
    (hG : G.Monic) (H : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk G H)) = Algebra.norm S
        (AdjoinRoot.mk (G.map φ) (H.map φ)) := by
  rw [normEqAeval hG, normEqAeval (hG.map φ), RingHom.map_det]
  have hdegImpl : (G.map φ).natDegree = G.natDegree := hG.natDegree_map φ
  let e : Fin (G.map φ).natDegree ≃ Fin G.natDegree := finCongr hdegImpl
  have hcmImpl : φ.mapMatrix (matrixNatDegree_2 G) = Matrix.reindex e e (matrixNatDegree_2 (G.map φ)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, matrixNatDegree_2,
      Matrix.of_apply]
    rw [← coeff_map, map_modByMonic φ hG, Polynomial.map_pow, map_X]
    rfl
  have hmapImpl : ∀ M : Matrix (Fin G.natDegree) (Fin G.natDegree) R,
      φ.mapMatrix (aeval M H) = aeval (φ.mapMatrix M) (H.map φ) := by
    intro M
    rw [aeval_eq_sum_range, aeval_eq_sum_range' (n := H.natDegree + 1)
      (Nat.lt_succ_of_le (natDegree_map_le))]
    simp only [map_sum, coeff_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow]
    ext i j
    simp [Matrix.smul_apply]
  rw [hmapImpl, hcmImpl, ← Matrix.coe_reindexAlgEquiv S S e, aeval_algHom_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.det_reindex_self]

end Resultant

section MvPolynomialPolynomialConstBallData
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma mvPolynomialIdentity_208 (C : MvPolynomialPolynomialConstBallData Ω) (i : K →+* AlgebraicNumbers) (P : subringInProof_4 K) :
    C.d (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] P) =
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] (MvPolynomial.pderiv 1 P) := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  induction P using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : C.d (ψ (MvPolynomial.X n)) = ψ (MvPolynomial.pderiv 1 (MvPolynomial.X n)) := by
      fin_cases n <;> simp [ψ, MvPolynomial.pderiv_X, C.hOneIdentity_4]
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul,
      map_add, map_mul, map_mul, hX]

private lemma evalIdentity_134 (C : MvPolynomialPolynomialConstBallData Ω) (i : K →+* AlgebraicNumbers) (s : Ω) (P : (subringInProof_4 K)[X]) :
    C.d (P.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s) =
      (natDegreeBound 1 P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s +
        (derivative P).eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t])
            s * C.d s := by
  set ψ := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (natDegreeBound 1 P).eval₂ ψ s = ∑ j ∈ P.support,
      ψ (MvPolynomial.pderiv 1 (P.coeff j)) * s ^ j := by
    simp only [natDegreeBound, eval₂_finsetSum, eval₂_monomial]
  have e3Impl : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, e3Impl, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, mvPolynomialIdentity_208]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

private lemma mvPolynomialLeTotalDegree_9 (i : K →+* AlgebraicNumbers) (P : subringInProof_4 K) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X] P).natDegree ≤ P.totalDegree := by
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, RingHom.coe_comp,
      Function.comp_apply]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans ?_)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega

end MvPolynomialPolynomialConstBallData

theorem finiteDimensionalAlgebraicNumbers : NumberFieldAlgebraicNumbersCondition_5 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF htsImpl hs hR
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let algebraicNumbersEval : subringInProof_4 K →+* AlgebraicNumbers⟮C.t⟯ :=
    MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp i) ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
  set ψ : subringInProof_4 K →+* Ω := MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t] with hDerivativeEqPow
  have hψ : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp algebraicNumbersEval = ψ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
    · simp [algebraicNumbersEval, ψ]
    · fin_cases n <;> simp [algebraicNumbersEval, ψ]
  have logHeightLeFinrank : ∀ P : (subringInProof_4 K)[X], aeval s (P.map algebraicNumbersEval) = P.eval₂ ψ s := fun P => by
    rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact htsImpl)
  have hsi : IsIntegral AlgebraicNumbers⟮C.t⟯ s := .of_finite _ s
  have hminImpl : G.map algebraicNumbersEval = minpoly AlgebraicNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hF.monic.map algebraicNumbersEval)
      (minpoly.dvd _ s (by rw [logHeightLeFinrank]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hF.monic.natDegree_map, hF.deg, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers⟮C.t⟯[X], Algebra.norm AlgebraicNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgebraicNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : (subringInProof_4 K)[X], algebraicNumbersEval (finrankBound G H) = Algebra.norm AlgebraicNumbers⟮C.t⟯ (H.eval₂ ψ s) := by
    intro H
    rw [finrankBound, normIdentity_29 algebraicNumbersEval hF.monic, hminImpl, hnorm, logHeightLeFinrank]
  have hd := evalIdentity_134 C i s G
  rw [← hDerivativeEqPow, hs, map_zero] at hd
  have hf : (mvPolynomialLam G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1))).eval₂ ψ s =
      (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    simp only [mvPolynomialLam, eval₂_add, eval₂_mul, eval₂_C, map_mul, map_pow, map_zero, map_neg, map_one,
        zero_mul,
      zero_add]
    have h1 : ψ (MvPolynomial.X 0) = 1 := by simp [hDerivativeEqPow]
    have hl : ψ (MvPolynomial.C (l : K)) = l := by simp [hDerivativeEqPow]
    rw [eval₂_neg, eval₂_one, eval₂_pow, eval₂_C, h1, one_pow, hl]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← logHeightLeFinrank, ← derivative_map, hminImpl]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  set ν := Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) with hν
  have hΔ : algebraicNumbersEval (finrankBound G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hΦ : algebraicNumbersEval (finrankBound G (mvPolynomialLam G 0 (-1) (MvPolynomial.C (l : K) * MvPolynomial.X 0 ^ (a - 1)))) =
      algebraicNumbersEval (finrankBound G (derivative G)) * ν := by
    rw [hres, hres, hf, map_mul]
  let ρ : subringInProof_4 K →+* AlgebraicNumbers[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp i) ![1, X]
  have hρ : ∀ P, ((algebraicNumbersEval P : AlgebraicNumbers⟮C.t⟯) : Ω) = aeval C.t (ρ P) := by
    have : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp algebraicNumbersEval = (aeval C.t).toRingHom.comp ρ := by
      rw [hψ]
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp [ψ, ρ]
      · fin_cases n <;> simp [ψ, ρ]
    exact fun P => congrArg (fun f => f P) this
  refine ⟨ha, h2, hF, ?_, ?_, ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (l : K)).mul
        (MvPolynomial.isHomogeneous_X_pow 0 (a - 1))
  · let _ : Algebra K AlgebraicNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers := IsAlgClosed.lift
    let subringAlgebraicClosure : subringInProof_4 (AlgebraicClosure K) →+* AlgebraicNumbers⟮C.t⟯ :=
      MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp j.toRingHom) ![1, AdjoinSimple.gen AlgebraicNumbers C.t]
    have hcomp : subringAlgebraicClosure.comp (MvPolynomial.map (algebraMap K (AlgebraicClosure K))) = algebraicNumbersEval := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun n => ?_)
      · simp only [subringAlgebraicClosure, algebraicNumbersEval, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
          AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
        rfl
      · simp [subringAlgebraicClosure, algebraicNumbersEval]
    have hBaseMembership : (G.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))).Monic :=
        hF.monic.map _
    have hirr : Irreducible (G.map algebraicNumbersEval) := hminImpl ▸ minpoly.irreducible hsi
    have key : ∀ P : (subringInProof_4 (AlgebraicClosure K))[X], IsUnit P.leadingCoeff → IsUnit (P.map subringAlgebraicClosure) →
        IsUnit P := by
      intro P hu hmuImpl
      have h0 : subringAlgebraicClosure P.leadingCoeff ≠ 0 := (hu.map subringAlgebraicClosure).ne_zero
      have hP := natDegree_eq_zero_of_isUnit hmuImpl
      rw [natDegree_map_of_leadingCoeff_ne_zero _ h0] at hP
      have hc : P.coeff 0 = P.leadingCoeff := by rw [leadingCoeff, hP]
      rw [eq_C_of_natDegree_eq_zero hP, hc]
      exact isUnit_C.2 hu
    refine irreducible_iff.2 ⟨fun hu => ?_, fun P Q hPQ => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      rw [hF.monic.natDegree_map, hF.deg] at this
      omega
    · have hlc : P.leadingCoeff * Q.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hPQ, hBaseMembership.leadingCoeff]
      have hmapImpl : G.map algebraicNumbersEval = P.map subringAlgebraicClosure * Q.map subringAlgebraicClosure := by
        rw [← Polynomial.map_mul, ← hPQ, Polynomial.map_map, hcomp]
      rcases hirr.isUnit_or_isUnit hmapImpl with h | h
      · exact Or.inl (key P (isUnit_iff_exists_inv.2 ⟨_, hlc⟩) h)
      · exact Or.inr (key Q (isUnit_iff_exists_inv.2 ⟨_, (mul_comm _ _).trans hlc⟩) h)
  · intro h hIsHomogeneousIdentity_3 adjoinRoot_13
    obtain ⟨k, hk⟩ := hIsHomogeneousIdentity_3
    obtain ⟨m, hm⟩ := adjoinRoot_13
    have hValueNeZero_15 := hΔ
    rw [hk, map_mul] at hValueNeZero_15
    have listHeightLog : algebraicNumbersEval h ≠ 0 := left_ne_zero_of_mul hValueNeZero_15
    have hk0Impl : algebraicNumbersEval k ≠ 0 := right_ne_zero_of_mul hValueNeZero_15
    have hmkImpl : algebraicNumbersEval m = algebraicNumbersEval k * ν := by
      have := hΦ
      rw [hk, hm, map_mul, map_mul, mul_assoc] at this
      exact mul_left_cancel₀ listHeightLog this
    have hB : ρ k ≠ 0 := by
      intro h0
      apply hk0Impl
      have := hρ k
      rw [h0, map_zero] at this
      exact_mod_cast this
    have coreInProof_93 := hR (ρ m) (ρ k) hB (by rw [← hρ, ← hρ, hmkImpl]; push_cast; ring)
    have hdegImpl : (ρ k).natDegree ≤ k.totalDegree := mvPolynomialLeTotalDegree_9 i k
    have hom : ∀ j ≤ G.natDegree, (G.coeff j).IsHomogeneous (a * (G.natDegree - j)) := by
      intro j hj
      rw [hF.deg] at hj ⊢
      exact hF.hom j hj
    have coeffInProof_52 := finrankBoundLeNatDegree hF.monic hom
    rw [hk, MvPolynomial.totalDegree_mul_of_isDomain (fun h0 => listHeightLog (by rw [h0, map_zero]))
      (fun h0 => hk0Impl (by rw [h0, map_zero])), hF.deg] at coeffInProof_52
    have e : C.transcendentalEqFinrank * (a * (C.transcendentalEqFinrank - 1)) = a * C.transcendentalEqFinrank * (C.transcendentalEqFinrank - 1) := by ring
    omega

end ExplicitBounds.PlaneModelReduction
