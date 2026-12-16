module

public import P.BombieriLangHeights.GeneralTypeModels.BigDivisorial
public import P.BombieriLangHeights.GeneralTypeModels.IsRegularLocalRingLocalization
public import P.ThetaIntegralModels.ThetaFunctionCharts.IsDomainLocalization

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial Arithmetic.V.EffectiveForm

variable {K : Type} [Field K]

namespace EtaleChart

private theorem mvPolynomialIdentity_178 {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype σ] (D : Derivation R K M) (z : σ → K)
    (q : MvPolynomial σ ℤ) :
    D (aeval z q) = ∑ l, aeval z (pderiv l q) • D (z l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have e : ∀ l, aeval z (pderiv l (p * X i)) • D (z l) =
        z i • (aeval z (pderiv l p) • D (z l)) +
          (if l = i then aeval z p • D (z i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_smul, mul_smul, add_comm]
      · simp [h, mul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz, add_comm]

theorem aevalMembership_6 {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def matrixMvPolynomial_7 (A : EtaleChart y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def mvPolynomialInProof_500 (A : EtaleChart y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (matrixMvPolynomial_7 A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem inrEqAeval {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : EtaleChart y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (mvPolynomialInProof_500 A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (matrixMvPolynomial_7 A)
  have mulLeAdd : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := mvPolynomialIdentity_178 D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, matrixMvPolynomial_7] using h.symm
  have hdetImpl : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (matrixMvPolynomial_7 A).det from
      (RingHom.map_det (aeval z).toRingHom (matrixMvPolynomial_7 A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((matrixMvPolynomial_7 A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (matrixMvPolynomial_7 A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have hPowEqCoord : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← mulLeAdd, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, hdetImpl, one_smul]
    _ = _ := by
        rw [hPowEqCoord]
        simp only [mvPolynomialInProof_500, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem wMemF {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def subfieldInProof_100 {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (V : Submodule K M) : Subfield K where
  carrier := {w | D w ∈ V}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact V.add_mem ha hb
  zero_mem' := by simp
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact V.neg_mem ha
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
    exact V.smul_mem _ ha


section Independent

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k : Type} [Field k] [Algebra k K]

private theorem kaehlerDifferentialEqZero_2 (A : EtaleChart y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := wMemF A.top (subfieldInProof_100 (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [inrEqAeval _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem isTranscendenceBasisGtInl (A : EtaleChart y n) (htrImpl : HasTrdeg k K n) :
    IsTranscendenceBasis k fun l => A.x (.inl l) := by
  classical
  set u : Fin n → K := fun l => A.x (.inl l)
  set L := IntermediateField.adjoin k (Set.range u)
  have hsub : Subsingleton Ω[K⁄L] := by
    have key : ∀ ω : Ω[K⁄L], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D L K)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact kaehlerDifferentialEqZero_2 A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine wMemF A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := htrImpl
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev MvPolynomialCarrier_7 (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def elimInl_19 (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → MvPolynomialCarrier_7 k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def mvPolynomialInProof_938 (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomialCarrier_7 k n s :=
  aeval (elimInl_19 k n s)

private def elimMvPolynomial_6 (A : EtaleChart y n) : Fin A.s ⊕ Unit → MvPolynomialCarrier_7 k n A.s :=
  Sum.elim (fun i => mvPolynomialInProof_938 k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * mvPolynomialInProof_938 k n A.s (matrixMvPolynomial_7 A).det - 1)

private abbrev IdealSpanCarrier (A : EtaleChart y n) : Type :=
  MvPolynomialCarrier_7 k n A.s ⧸ Ideal.span (Set.range (elimMvPolynomial_6 k A))

private theorem pderivEqMvPolynomial_10 {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (mvPolynomialInProof_938 k n s g) = mvPolynomialInProof_938 k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialInProof_938]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show mvPolynomialInProof_938 k n s (X m) = elimInl_19 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [elimInl_19, pderiv_X]
    · simp [elimInl_19, pderiv_X, Pi.single_apply]

private theorem pderivEqZero_42 {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (mvPolynomialInProof_938 k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialInProof_938]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show mvPolynomialInProof_938 k n s (X m) = elimInl_19 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [elimInl_19]
    · simp [elimInl_19, pderiv_X]

variable (A : EtaleChart y n)

private def preSubmersivePresentationFreeRing : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (IdealSpanCarrier k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := elimMvPolynomial_6 k A) id Function.injective_id

private theorem jacobiMatrixEqPderiv (i j : Fin A.s ⊕ Unit) :
    (preSubmersivePresentationFreeRing k A).jacobiMatrix i j = pderiv i (elimMvPolynomial_6 k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobiMatrixEqLift : (preSubmersivePresentationFreeRing k A).jacobiMatrix.det =
    mvPolynomialInProof_938 k n A.s (matrixMvPolynomial_7 A).det * mvPolynomialInProof_938 k n A.s (matrixMvPolynomial_7 A).det := by
  set M := (preSubmersivePresentationFreeRing k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobiMatrixEqPderiv, elimMvPolynomial_6, pderivEqZero_42]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (mvPolynomialInProof_938 k n A.s).toRingHom.mapMatrix (matrixMvPolynomial_7 A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobiMatrixEqPderiv, elimMvPolynomial_6, pderivEqMvPolynomial_10, matrixMvPolynomial_7]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobiMatrixEqPderiv, elimMvPolynomial_6, pderivEqZero_42, pderiv_X]

private theorem isUnitMatrix_2 : IsUnit (algebraMap (MvPolynomialCarrier_7 k n A.s) (IdealSpanCarrier k A)
    (mvPolynomialInProof_938 k n A.s (matrixMvPolynomial_7 A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (IdealSpanCarrier k A) (X (Sum.inr ()) : MvPolynomialCarrier_7 k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (MvPolynomialCarrier_7 k n A.s) (IdealSpanCarrier k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def submersivePresentationFreeRing : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (IdealSpanCarrier k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := preSubmersivePresentationFreeRing k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, jacobiMatrixEqLift, map_mul]
    exact (isUnitMatrix_2 k A).mul (isUnitMatrix_2 k A)

private theorem etaleMvPolynomial_3 : Algebra.Etale (MvPolynomial (Fin n) k) (IdealSpanCarrier k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (IdealSpanCarrier k A) :=
    (submersivePresentationFreeRing k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : EtaleChart y n)

private def evalAeval_7 : MvPolynomialCarrier_7 k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem evalAevalEqAeval_2 (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    evalAeval_7 k A (mvPolynomialInProof_938 k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvPolynomialInProof_938]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show mvPolynomialInProof_938 k n A.s (X m) = elimInl_19 k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [elimInl_19, evalAeval_7]
    · simp [elimInl_19, evalAeval_7]

private theorem idealLeRingHom :
    Ideal.span (Set.range (elimMvPolynomial_6 k A)) ≤ RingHom.ker (evalAeval_7 k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [elimMvPolynomial_6, evalAevalEqAeval_2, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (matrixMvPolynomial_7 A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, elimMvPolynomial_6, Sum.elim_inr, map_sub, map_mul, map_one,
      evalAevalEqAeval_2]
    rw [show evalAeval_7 k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [evalAeval_7], h,
      sub_self]

private def idealQuotient_14 : IdealSpanCarrier k A →+* K :=
  Ideal.Quotient.lift _ (evalAeval_7 k A) fun _ ha => RingHom.mem_ker.mp (idealLeRingHom k A ha)

private theorem idealQuotientEqAeval (r : MvPolynomial (Fin n) k) :
    idealQuotient_14 k A (algebraMap _ (IdealSpanCarrier k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (MvPolynomialCarrier_7 k n A.s) (IdealSpanCarrier k A),
    Ideal.Quotient.algebraMap_eq, idealQuotient_14, Ideal.Quotient.lift_mk]
  simp [evalAeval_7]

private theorem idealQuotientMemAdjoin (c : IdealSpanCarrier k A) :
    idealQuotient_14 k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [idealQuotient_14, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [evalAeval_7] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [evalAeval_7] using h
    · simp only [evalAeval_7, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine aevalMembership_6 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def adjoinRange_17 : IdealSpanCarrier k A →+* Algebra.adjoin k (Set.range A.x) :=
  (idealQuotient_14 k A).codRestrict _ (idealQuotientMemAdjoin k A)

private theorem surjectiveAdjoinRange : Function.Surjective (adjoinRange_17 k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, idealQuotient_14 k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (IdealSpanCarrier k A) (X l), by
        rw [idealQuotientEqAeval, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [idealQuotient_14, evalAeval_7]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (IdealSpanCarrier k A) (C r), by
      rw [idealQuotientEqAeval, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem ringHomEqBot_2 (htrImpl : HasTrdeg k K n) :
    (RingHom.ker (adjoinRange_17 k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : adjoinRange_17 k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← idealQuotientEqAeval]
    exact congrArg Subtype.val h1
  exact (isTranscendenceBasisGtInl A htrImpl).1 (h2.trans (map_zero _).symm)

theorem isRegularLocalRingLocalization_3 (htrImpl : HasTrdeg k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := adjoinRange_17 k A
  have := etaleMvPolynomial_3 k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := isRegularLocalRingLocalization_2 R _ q'
  have : IsDomain D := Arithmetic.MatrixConditionSubmonoidSingleData.isDomainLocalization_3 (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (IdealSpanCarrier k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (IdealSpanCarrier k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have ht0Impl : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left ht0Impl
  have hunder : (RingHom.ker (algebraMap (IdealSpanCarrier k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [ringHomEqBot_2 k A htrImpl]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (ringHomEqBot_2 k A htrImpl).le)
  have hkerImpl := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle hunder
  let e := RingHom.quotientKerEquivOfSurjective (surjectiveAdjoinRange k A)
  let g0Impl : IdealSpanCarrier k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (IdealSpanCarrier k A) D) fun c hc => by
      rw [← hkerImpl] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := g0Impl.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (IdealSpanCarrier k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change g0Impl (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := surjectiveAdjoinRange k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro b1Impl b2Impl h
      obtain ⟨c1, rfl⟩ := surjectiveAdjoinRange k A b1Impl
      obtain ⟨c2, rfl⟩ := surjectiveAdjoinRange k A b2Impl
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end EtaleChart

end Arithmetic.V.SchemeSetting
