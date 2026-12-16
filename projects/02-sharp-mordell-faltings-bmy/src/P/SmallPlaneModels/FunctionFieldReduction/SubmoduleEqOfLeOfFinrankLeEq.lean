module
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne
public import P.SmallPlaneModels.FunctionFieldReduction.OneBound

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem algebraMapIdentity_244 {c : F} {u : L} (hc : R.valuationValueGroup (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.existsPresheafStalk (algebraMap F L c * u) = R.cardFactorial_5 (algebraMap F k c) • R.existsPresheafStalk u := by
  have hcWImpl : algebraMap F L c ∈ R.W := iffValuationLeOneIff.mpr hc
  refine ⟨mul_mem hcWImpl hu, ?_⟩
  rw [huHcardIdentity_2 hcWImpl hu, IsScalarTower.algebraMap_apply F k L, algebraMapIdentity_78, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem oneIdentity_234 : R.cardFactorial_5 1 = 1 := by
  apply (algebraMap cardFactorial FrameCondition).injective
  rw [← algebraMapIdentity_78, map_one, map_one, huHcardEqOne]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem valueEqZero_1156 : R.cardFactorial_5 0 = 0 := by
  apply (algebraMap cardFactorial FrameCondition).injective
  rw [← algebraMapIdentity_78, map_zero, map_zero, coeffEqZero_4]

theorem constantZeroMapZero {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.UnivSupCondition_3 u)
    {constantZeroImpl : L} (hB0 : R.valuationValueGroup constantZeroImpl = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, constantZeroImpl * g a = ∑ q, algebraMap F L (w a q) * u q)
    (hvImpl : ∀ a q, R.valuationValueGroup (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (hJImpl : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.UnivSupCondition_3 g := by
  have hConstantZeroIdentity_6 : constantZeroImpl ∈ R.W := iffValuationLeOneIff.mpr hB0.le
  have hConstantZeroDistinct : constantZeroImpl ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have htermImpl : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (algebraMapIdentity_244 (hvImpl a q) (hu.mem q)).1
  have hConstantZeroIdentity_4 : ∀ a, constantZeroImpl * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => htermImpl a q
  have hgW : ∀ a, g a ∈ R.W := fun a => by
    have := (mapInvInvOneMem (hConstantZeroIdentity_4 a) hB0).1
    rwa [mul_div_cancel_left₀ _ hConstantZeroDistinct] at this
  refine ⟨hgW, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.existsPresheafStalk (constantZeroImpl * g a) =
      ∑ q, R.cardFactorial_5 (algebraMap F k (w a q)) • R.existsPresheafStalk (u q) := fun a => by
    rw [hg a, sumIdentity_50 fun q _ => htermImpl a q]
    exact Finset.sum_congr rfl fun q _ => (algebraMapIdentity_244 (hvImpl a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.cardFactorial_5 (algebraMap F k (w a q))) • R.existsPresheafStalk (u q) = 0 := by
    have h1 : ∑ a, l a • R.existsPresheafStalk (constantZeroImpl * g a) = R.existsPresheafStalk constantZeroImpl * ∑ a, l a • R.existsPresheafStalk (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [huHcardIdentity_2 hConstantZeroIdentity_6 (hgW a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [hJImpl] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [oneIdentity_234] using hc
  · intro a _ hab
    simp [hab, valueEqZero_1156]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem OrthonormalCondition.mvPolynomialNeZero (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := transcendentalInProof h.spanEqTop_2.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem aevalEqCoeff_9 {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem OrthonormalCondition.aevalNeAlgebraMap [submoduleInProof_4 k L]
    (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.valuationValueGroup (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.aevalIdentity_60 F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.algebraMapEqOne_3 F (h.mvPolynomialNeZero hP)
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.mvPolynomialNeZero (mul_ne_zero (C_ne_zero.mpr hd0Impl) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem OrthonormalCondition.algebraMapGt_12 [submoduleInProof_4 k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.OrthonormalCondition (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.UnivSupCondition_3 fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, hOneBound_30, hc⟩ := h.aevalNeAlgebraMap (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have hmapImpl : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aevalEqCoeff_9 (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun hmapImpl f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, hJImpl, hvImpl⟩ := oneBound_222 (R.valuationValueGroup.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.UnivSupCondition_3 fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.powGt_22.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have hYIdentity_2 : R.UnivSupCondition_3 fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine constantZeroMapZero hu hOneBound_30 (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => hvImpl a q)
      (J := J) (fun a b => hJImpl a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert hYIdentity_2.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem AlgebraMapGenusIdentityGenusSpanEq.algebraMapGt_12 [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] (h : R.AlgebraMapGenusIdentityGenusSpanEq K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.UnivSupCondition_3 fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.existsMatrixFinrank_2
  exact hy.algebraMapGt_12 E

theorem MemTranscendentalTranscendentalData.finiteDimensionalEqFinrank_3 [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] {t : L} (h : R.MemTranscendentalTranscendentalData t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional cardFactorial (R.submoduleCardFactorial E) ∧ finrank cardFactorial (R.submoduleCardFactorial E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.existsMatrixFinrank_2
  have hy' : R.OrthonormalCondition (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := OrthonormalCondition.algebraMapGt_12 (F := k) hy' E
  have heImpl : R.UnivSupCondition_3 fun a => (e a : L) := by simpa using he
  have hspanImpl : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.submoduleCardFactorial E = Submodule.span cardFactorial (Set.range fun a => R.existsPresheafStalk (e a : L)) :=
    (congrArg R.submoduleCardFactorial hspanImpl).symm.trans heImpl.submoduleIdentity_102
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite cardFactorial (Set.finite_range _)
  · rw [hres, finrank_span_eq_card heImpl.linearIndependent, Fintype.card_fin]

theorem MemTranscendentalTranscendentalData.finrankBound_46 [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] {t : L} (h : R.MemTranscendentalTranscendentalData t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule cardFactorial FrameCondition} [FiniteDimensional cardFactorial E']
    (hE : ∀ f ∈ E, R.existsPresheafStalk f ∈ E') : finrank k E ≤ finrank cardFactorial E' := by
  rw [← (h.finiteDimensionalEqFinrank_3 E).2]
  exact Submodule.finrank_mono (iffSubmoduleSpanLe_3.mpr hE)

theorem MemTranscendentalTranscendentalData.submoduleEqOfLeOfFinrankLeEq [submoduleInProof_4 k L] [submoduleInProof_4 cardFactorial FrameCondition] {t : L} (h : R.MemTranscendentalTranscendentalData t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule cardFactorial FrameCondition} [FiniteDimensional cardFactorial E']
    (hE : ∀ f ∈ E, R.existsPresheafStalk f ∈ E') (hd : finrank cardFactorial E' ≤ finrank k E) : R.submoduleCardFactorial E = E' :=
  Submodule.eq_of_le_of_finrank_le (iffSubmoduleSpanLe_3.mpr hE) ((h.finiteDimensionalEqFinrank_3 E).2 ▸ hd)

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
