import P.TranscendenceValuations.CurvePlaces.WEqAdjoin
import P.TranscendenceValuations.BoundedComplexityLifts.IsHomogeneousAevalCondition
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck
set_option autoImplicit false

noncomputable section
namespace UniformPoints.FgAdjoinOfFiniteInrInjectiveTheory.Y
open MvPolynomial IntermediateField Set GT
open ValuationHeightToolkit (colLeSpan)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem zModIff {z : σ → K} {P : MvPolynomial σ k} : P ∈ colLeSpan k z ↔ aeval z P = 0 := Iff.rfl
theorem comapIdentity_7 {z : σ → K} {x : σ → F} (h : colLeSpan k z ≤ colLeSpan k x) (f : τ → σ) : colLeSpan k (z ∘ f) ≤ colLeSpan k (x ∘ f) := fun P m => by
  rw [zModIff, ← aeval_rename] at m ⊢
  exact h m
theorem coeffEqSupport [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : colLeSpan k η' = colLeSpan k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ colLeSpan k (Sum.elim η' x')) :
    ∃ x : τ → F, colLeSpan k (Sum.elim η' x') ≤ colLeSpan k (Sum.elim η x) ∧ A ∉ colLeSpan k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, specCommRingCat_9, j, j', rfl, rfl⟩ := ValuationHeightToolkit.ChowForms.finrankEqWithTop h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ specCommRingCat_9) y) B := ⟨aeval (Sum.elim (C ∘ specCommRingCat_9) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (colLeSpan K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (colLeSpan K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem mvPolynomialEqCoeff_3 (factorialBound : BoundedComplexity.NumberFieldFinrankCondition_2) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ colLeSpan k (Sum.elim η ξ))
    (b : ∀ A ∈ colLeSpan k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ colLeSpan k (Sum.elim η x) → colLeSpan k (Sum.elim η ξ) ≤ colLeSpan k (Sum.elim η x)) : colLeSpan k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := factorialBound k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (comapIdentity_7 l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [zModIff, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem adjoinEqMvPolynomial (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (submoduleInProof_24 : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    colLeSpan k z = colLeSpan k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 submoduleInProof_24)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    UniformBounds.EssFiniteTypeIffFgTopIffTheory.adjoinEqTop_3 _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [zModIff, zModIff, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem toAffinePoint (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : colLeSpan k z ≤ colLeSpan k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem aevalIdentity_11 (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem pNeNatDegree_2 (down : UniformBounds.SubringContainsSpecialLinear_2) [Finite σ] (j : K →ₐ[k] L) (algebraicIndependentElim : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : GeneralType F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    GeneralType k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← UniformBounds.CertFiniteEmptyTheory.adjoinIdentity_7] at g hu
  refine ⟨?_, fun z => u0 (coeffEqSupport (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := UniformBounds.EssFiniteTypeIffFgTopIffTheory.adjoinEqTop_3 _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (algebraicIndependentElim ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds.StopLinTheory.vanishingIdealIff j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (algebraicIndependentElim Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, UniformBounds.CertFiniteEmptyTheory.adjoinIdentity_7, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) [IsAlgClosed F] (f : UniformBounds.IntermediateFieldCharZeroCondition k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, colLeSpan k z ≤ colLeSpan k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 k K f F
  have li := (evalEqSum.1 k F L K j f (fun a h => mem_bot.2 (coeffEqSupport h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => toAffinePoint j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact toAffinePoint j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (colLeSpan F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (colLeSpan k z).map (MvPolynomial.map (algebraMap k F)) ≤ colLeSpan F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (aevalIdentity_11 j z Q).trans (by rw [zModIff.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open FunctionFieldHeights (AlgebraicClosureCarrier)
open BoundedComplexity
open GrpLeadingCoeffNeZeroTheory (matrixInProof_2)
variable {K σ μ : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {g : ℕ}
theorem pNeNatDegree (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) AlgebraicClosureCarrier} (p : matrixInProof_9 g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, matrixInProof_2 (U 1 g) c ∧ algebraMap AlgebraicClosureCarrier K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial AlgebraicClosureCarrier) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := coeffEqSupport (k := AlgebraicClosureCarrier) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (mNePolynomial AlgebraicClosureCarrier Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.supportEqAlgebraMap o i, (algebraMap AlgebraicClosureCarrier K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId AlgebraicClosureCarrier K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, matrixInProof_2 g c ∧ algebraMap AlgebraicClosureCarrier K c = a.coeff α) : ∃ b, matrixInProof_9 g b ∧ MvPolynomial.map (algebraMap AlgebraicClosureCarrier K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap AlgebraicClosureCarrier K).injective
  have : MvPolynomial.map (algebraMap AlgebraicClosureCarrier K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (coeffEqSign : SubringEqvCondition) (idsInProof : SubringIdealCondition) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ AlgebraicClosureCarrier)} (hI : IdealSpanCondition_3 g I) {z : σ → K}
    (mp : colLeSpan AlgebraicClosureCarrier z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ AlgebraicClosureCarrier} (ha : ∀ l, matrixInProof_9 g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ AlgebraicClosureCarrier} (q0 : Q ∉ colLeSpan AlgebraicClosureCarrier w) (hQ : matrixInProof_9 g Q) (F : IntermediateField ℚ AlgebraicClosureCarrier)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → AlgebraicClosureCarrier, (∀ i, y i ∈ F) → colLeSpan AlgebraicClosureCarrier w ≤ colLeSpan AlgebraicClosureCarrier y → eval y Q = 0) :
    ∃ P ∉ colLeSpan AlgebraicClosureCarrier z, matrixInProof_9 (U 71 g) P ∧ ∀ y : σ → AlgebraicClosureCarrier, (∀ i, y i ∈ F) → I ≤ colLeSpan AlgebraicClosureCarrier y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := xBound_3 25 g
  have l2Impl := xBound_3 60 g
  have expLeNorm := xBound_3 69 g
  have auxTerm := (idsInProof K σ μ g (by omega)).2.1 I hI
  have smImpl : MatrixSymCondition (U 60 g) (Sum.elim z w) := ((idsInProof K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, auxTerm _ mp⟩ fun l => by
    cases l with
    | inl i => exact subringInProof_160 z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (matrixInProof_45 le_rfl)
  obtain ⟨P, p0, hP, natDegreeBound⟩ := ((idsInProof K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (matrixInProof_45 le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, matrixInProof_9 (U 69 g) A → aeval y A = 0 → A ∈ colLeSpan AlgebraicClosureCarrier z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := natDegreeBound A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (colLeSpan AlgebraicClosureCarrier y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, mvPolynomialInProof_5, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : subringInProof_5 (U 69 g) z y := (subgroupInProof_4.self z).smImpl ⟨(mp.2 mvPolynomialInProof_5.1 ((auxTerm q mvPolynomialInProof_5).le fun A u v => gp A (v.mono monotoneLe) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (coeffEqSign AlgebraicClosureCarrier σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.normLeSingle (matrixInProof_45 le_rfl))
  have le : colLeSpan AlgebraicClosureCarrier (Sum.elim z w) ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim y w') := smImpl.2.le fun A u v => (s' A v).1 u
  have y0Impl : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono expLeNorm)).2 e)
  have fractionRingSubring : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have arithmeticSearchHeights : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [zModIff, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [zModIff, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq y0Impl this : w' i = _) ▸ div_mem (fractionRingSubring _) (fractionRingSubring _)
  have := (s' _ ((hQ.mono l2Impl).supportEqAlgebraMap (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' arithmeticSearchHeights (comapIdentity_7 le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open UniformPoints.W in
theorem logHeightBound (u : ∀ i g, U i g ≤ ackIterateSuccApply 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ ackIterateSuccApply 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ ackIterateSuccApply 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ ackIterateSuccApply 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ ackIterateSuccApply 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : Bd 19 100 s (C₁ s) := (Bd.eNNRealIdentity (j := 0) (b₁ s) .subInProof_2).mono
  have a0 : Bd 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .succImpl (.add (.mul .ackBound (.add .subInProof_2 (.mul a .subInProof_2))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : Bd 19 1000 s (U 25 g₀) := (Bd.eNNRealIdentity (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : Bd 19 2 s (100 ^ 4) := .pow .ackBound .ackBound
  have a2 : Bd 19 1002 s (C₂ g₁) := Bd.isHomogeneousEqMatrix (k := 18) ((b₂ g₁).trans (ackMonoRightIterateLeOfLeLe (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : Bd 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (Bd.eNNRealIdentity (u 35 _) (Bd.eNNRealIdentity (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have a4Impl : Bd 19 12000 s (C₃ g₃) := (Bd.eNNRealIdentity (b₃ g₃) a3).mono
  exact (Bd.eNNRealIdentity (u 71 _) (a4Impl.add a3.mono)).mono
end UniformPoints.FgAdjoinOfFiniteInrInjectiveTheory.Y
