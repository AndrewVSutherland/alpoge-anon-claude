import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.SingleIdentity
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix

theorem ContainsSpecialLinearSubring_3.natDegreeNeEval (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) {K : Ground} [NumberField K] {A : Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ} {c : Embedding A m} (s : EmbeddingDimAddSubgroupToOverData c) (f : subalgebraEnd_2 A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : matrixInProof_25 A.dim A.dim, MatrixCondition_7 s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.existsNumberFieldFinrank
  obtain ⟨add, -, -, N, hN⟩ := mvPolynomialInProof_127 K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (mapsToIdentity s.X.Ω (existsEncArr b), s.π b) ∈ s.u := fun b => (s.emb.grImpl.2 _ _).2 (s.analyticAtGtPolynomial b).symm
  obtain ⟨n, n0, hn⟩ := s.un.factorialBoundIdentity.ker.2
  obtain ⟨a, ha⟩ := ContainsSpecialLinearSubring_3.totalDegreeEqAeval s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact ContainsSpecialLinearSubring_3.isHomogeneousMemAlgebraMap (s.emb.tr.ker.1 ((s.emb.grImpl.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem ContainsSpecialLinearSubring_3.mvPolynomialDvdAeval {g : ℕ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {φ : Fin 8 → matrixInProof_25 (8 * g) g} (h : Arithmetic.AbelianHeights.Dual.MatrixCastAddCondition_2 L φ) {b : ZmultiplesCarrier (Fin (8 * g))} {a : ZmultiplesCarrier (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → ZmultiplesCarrier (Fin g)) q) (m : b ∈ submoduleInProof_19 _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => ZmultiplesCarrier (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem ContainsSpecialLinearSubring_3.sMemEval {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : subringMvPolynomial Ω) (o' : subringMvPolynomial W) {φ : Fin 8 → matrixInProof_25 h g} {l : ℕ}
    (iso : subsemiringDep W Ω φ l) (on : ∀ x : Fin 8 → ZmultiplesCarrier (Fin g), ∃ a, ∀ i, φ i a = x i) {π : ZmultiplesCarrier (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ submoduleInProof_19 (Fin h))
    (up : ∀ a ∈ submoduleInProof_19 (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → matrixInProof_25 g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → ZmultiplesCarrier (Fin g)) k) ∧
      (∀ i, (MatrixCondition_7 Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ submoduleInProof_19 (Fin h)) ∧ MatrixSymCondition Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, MatrixSymCondition W W C y → MatrixSymCondition Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : matrixInProof_25 g g), MatrixCondition_7 Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : matrixInProof_25 h h, MatrixCondition_7 W W y ∧ (∀ b ∈ submoduleInProof_19 (Fin h), y b ∈ submoduleInProof_19 (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, smImpl, li⟩ := ContainsSpecialLinearSubring_3.fderivIdentity o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ submoduleInProof_19 (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, smImpl, fun C y => ContainsSpecialLinearSubring_3.cardDistinct o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), ContainsSpecialLinearSubring_3.matrixCondition_52 o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := ContainsSpecialLinearSubring_3.cardDistinct o o' (li i).1 (li i).2 (ContainsSpecialLinearSubring_3.ackMembership o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem mulEqDiagonal_2 (mvPolynomialInProof_127 : CanonicalHeights.ToOverIsMonHomCondition) : CanonicalHeights.MatrixDimCondition := by
  intro K _ A m c s
  have := s.existsNumberFieldFinrank
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := ContainsSpecialLinearSubring_3.sMemEval s.emb.tr.sg s.un.sg s.un.iso s.un.gEqInl s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (ContainsSpecialLinearSubring_3.mvPolynomialDvdAeval s.mvPolynomialDvdAeval (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := ContainsSpecialLinearSubring_3.natDegreeNeEval mvPolynomialInProof_127 s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end CanonicalHeights.P
