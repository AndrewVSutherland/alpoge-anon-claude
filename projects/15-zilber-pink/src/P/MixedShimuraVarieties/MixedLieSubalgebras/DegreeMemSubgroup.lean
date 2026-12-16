import P.MixedShimuraVarieties.MixedLieSubalgebras.AddIffSubmoduleSubmodule
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubgroupMembership
import P.MixedShimuraVarieties.MixedLieSubalgebras.EsToR

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hFMembershipIdentity
open Matrix Complex SiegelModularVarieties Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mulVecLinInProof_5 {m n m' n' : Type} (φ : Matrix m n ℚ → Matrix m' n' ℚ)
    (hφ : ∀ i j, (∀ A, φ A i j = 0) ∨ ∃ a b, ∀ A, φ A i j = A a b) {U : Submodule ℚ (Matrix m n ℚ)}
    {U' : Submodule ℚ (Matrix m' n' ℚ)} {N : ℕ} (h : SubmoduleSpanCondition U N) (e : ∀ A', A' ∈ U' ↔ ∃ A ∈ U, A' = φ A) : SubmoduleSpanCondition U' N := by
  have lin : IsLinearMap ℚ φ := ⟨fun A B => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z],
    fun c A => Matrix.ext fun i j => by rcases hφ i j with z | ⟨a, b, z⟩ <;> simp [z]⟩
  intro A' hA'
  obtain ⟨A, hA, rfl⟩ := (e _).1 hA'
  refine (Submodule.mem_comap (f := lin.mk' φ) (x := A)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, b, rfl⟩
  have : ∀ i j, ∃ z : ℤ, |z| ≤ N ∧ (z : ℚ) = φ (B.map Int.cast) i j := fun i j => by
    rcases hφ i j with z | ⟨a, c, z⟩
    exacts [⟨0, by simp, by simp [z]⟩, ⟨B a c, b a c, (z (B.map Int.cast)).symm⟩]
  choose B' b1Impl b2Impl using this
  exact Submodule.subset_span ⟨(e _).2 ⟨_, a, rfl⟩, Matrix.of B', b1Impl, Matrix.ext b2Impl⟩
theorem baseVarOneMem (l : submoduleFrame) (g : ℕ) {𝔲 : Sub r} {N : ℕ} (h : SubmoduleSpanCondition 𝔲 N) : TotalDegreeCondition (detNeAlgebraMap g 𝔲) N := by
  refine ⟨1, baseVarInProof_2 l (M := 0) (one_mem _), le_trans (mulVecLinInProof_5 (U' := (detNeAlgebraMap g 𝔲).toSubmodule) (analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℚ))
    (fun i j => ?_) h ((l.extInProof_7 g r).2.2.1 𝔲)) (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨a, B, b, ?_⟩)⟩
  · obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
      first
      | (refine .inl fun A => ?_; simp [analyticAtIdentity, detEqFromCols]; done)
      | (refine .inr ⟨i, j, fun A => ?_⟩; simp [analyticAtIdentity, detEqFromCols])
  · rw [inv_one, show derivationInProof (1 : submoduleAddSubmonoid (g + r)).1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul,
      Matrix.mul_one]
    exact c

theorem addIffSubmoduleSubmodule_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hs : SubmoduleSpanCondition 𝔲 N₀) : ∀ (𝔥 : Lie (g + r)) T₀ N, IntegralIdentityLogCondition 𝔥 T₀ → TotalDegreeCondition 𝔥 N →
    ∃ lieInProof_140, TotalDegreeCondition lieInProof_140 (N + N₀) ∧ ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition lieInProof_140 T ↔ ∃ T' ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) T, IntegralIdentityLogCondition 𝔥 T' := by
  obtain ⟨a1, -, a3, -⟩ := l.extInProof_7 g r
  obtain ⟨γ₀, g0Impl, g1⟩ := baseVarOneMem l g hs
  have ce : ∀ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ → ∀ A ∈ detNeAlgebraMap g 𝔲, derivationInProof γ.1 * A * derivationInProof γ⁻¹.1 = A := fun γ h A hA => by
    obtain ⟨S, -, rfl⟩ := (a3 𝔲 A).1 hA
    obtain ⟨-, γ₀, b, c, -, e⟩ := (l.extInProof_10 g r).2.2.1 γ h
    have := (((l.extInProof_10 g r).1 ℚ).2.2 _ ((G.f.coeffX g).2.1 γ₀).1 (b.map Int.cast) ((2 : ℚ)⁻¹ • c.map Int.cast)).2.2 0 0 0 S
      (by simp [SubringIsHomogeneousOneData])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← mulIdentity_12, mul_inv_cancel]
    simp [bkImpl, derivationInProof]
  intro 𝔥 T₀ N h ⟨γ, s1, s2⟩
  have nm := normalizerBound l 𝔲 h.2.1
  obtain ⟨lieInProof_140, e⟩ : ∃ lieInProof_140 : Lie (g + r), lieInProof_140.toSubmodule = (detNeAlgebraMap g 𝔲).toSubmodule ⊔ 𝔥.toSubmodule :=
    ⟨⟨_, fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (add_mem (add_mem ((detNeAlgebraMap g 𝔲).lie_mem ha hc) ((LieSubalgebra.mem_normalizer_iff' _ _).1
        (nm hd) _ ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (nm hb) _ hc)) (𝔥.lie_mem hb hd)⟩, rfl⟩
  have l1 : detNeAlgebraMap g 𝔲 ≤ lieInProof_140 := fun _ h => e.ge (Submodule.mem_sup_left h)
  have l2Impl : 𝔥 ≤ lieInProof_140 := fun _ h => e.ge (Submodule.mem_sup_right h)
  obtain ⟨𝔭, p1, -⟩ := (l.extInProof_3 g r).2.1
  refine ⟨lieInProof_140, ⟨γ, s1, e.trans_le (sup_le (g1.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ => ⟨l1 a, B, fun i j =>
    (b i j).trans (by omega), by rw [c, ce _ g0Impl A a, ce _ s1 A a]⟩)) (s2.trans (Submodule.span_mono fun A ⟨a, B, b, c⟩ =>
      ⟨l2Impl a, B, fun i j => (b i j).trans (by omega), c⟩)))⟩, fun T hT => ⟨fun a => ?_, fun ⟨T', a, b⟩ => ⟨hT, fun A hA =>
        (p1 A).1 (e.trans_le (sup_le (c := 𝔭.toSubmodule) (fun B hB => (p1 B).2 ((((l.extInProof_3 g r).2.2 T hT).2.2.2.2.2 𝔲
          hu).2.1.2.1 B hB)) fun B hB => (p1 B).2 (h.2.1 B hB)) hA), by
      simpa using sub_mem (integralBoundBound_2 l2Impl b.2.2) (integralBoundBound_2 l1 a.2)⟩⟩⟩
  obtain ⟨Y, y1Impl, Y', y2, hRLeY⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := integralBound (detNeAlgebraMap g 𝔲) ⊔ integralBound 𝔥)).2 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (e.le hA)
    rw [show toC (a + b) = toC a + toC b from Matrix.ext fun i j => Rat.cast_add _ _]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)) a.2.2)
  have z : ∀ t (S S' : subalgebraInProof_3 r ℂ), analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S + t • analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) S' = analyticAtIdentity 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using (a1 ℂ 0 0 t 0 0 0 0 S S').1
  have z0 : analyticAtIdentity 0 0 (0 : subringInProof_9 g r ℂ) 0 = 0 := by simpa using z 1 0 0
  obtain ⟨S, b1Impl, rfl⟩ : ∃ S : subalgebraInProof_3 r ℂ, S.IsSymm ∧ Y = analyticAtIdentity 0 0 0 S := by
    clear hRLeY
    induction y1Impl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := (a3 𝔲 A).1 hA
      refine ⟨_, (hu S hS).map Rat.cast, Matrix.ext fun i j => ?_⟩
      obtain ⟨i | i | i, rfl⟩ := (e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (e3Impl g r).surjective j <;>
        simp [toC, analyticAtIdentity, detEqFromCols]
    | zero => exact ⟨0, isSymm_zero, z0.symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨⟨S, a, rfl⟩, S', b, rfl⟩ := And.intro hx hy
      exact ⟨_, a.add b, by simpa using z 1 S S'⟩
    | smul t x _ hx =>
      obtain ⟨S, a, rfl⟩ := hx
      exact ⟨_, a.smul t, by simpa [z0] using z t 0 S⟩
  obtain ⟨c1, c2, c3Impl, ofNatCond, -⟩ := (l.extInProof_8 g r).2.1 _ hT.2 (morGt T) _ (((l.extInProof_8 g r).1 T hT).2.1.add (b1Impl.smul (I / 2)))
  have ofNatCond_2 := (l.extInProof_9 g r _ c1).2.2.1
  rw [c2, c3Impl, ofNatCond, smul_add, add_sub_right_comm, smul_smul, show 2 * I * (I / 2) = -1 by linear_combination I_mul_I] at ofNatCond_2
  have dvdRflAlg := ofNatCond_2.trans (Eq.trans (by simp [rankLeMinpoly]) ((congrArg (· + (-1 : ℂ) • analyticAtIdentity 0 0 0 S) (l.extInProof_9 g r T hT).2.2.1).trans
    (a1 ℂ _ _ _ _ _ _ _ _ _).1).symm)
  exact ⟨_, ⟨c1, by rw [dvdRflAlg, add_sub_cancel_left]; exact Submodule.smul_mem _ _ y1Impl⟩, c1, h.2.1, by
    rw [dvdRflAlg, ← hRLeY]; simpa using y2⟩

theorem addIffSubmoduleSubmodule (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {N₀ : ℕ} (hn : SubmoduleSpanCondition 𝔲 N₀) (g₁ r₁ : ℕ) :
    ∀ (𝔥 : Lie ((g₁ + g) + (r₁ + r))) X N, IntegralIdentityLogCondition 𝔥 X → TotalDegreeCondition 𝔥 N → ∃ lieInProof_140, TotalDegreeCondition lieInProof_140 (N + N₀) ∧ ∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r,
      IntegralIdentityLogCondition lieInProof_140 (boundedDegreeMembership s T) ↔ ∃ T' ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) T, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership s T') := by
  have hu' : ∀ S ∈ 𝔲.map (arithmeticActionIdentity_3 ℚ r₁ r), S.IsSymm := by
    rintro _ ⟨S, h, rfl⟩
    exact (IsSymm.fromBlocks isSymm_zero transpose_zero (hu S h)).submatrix _
  have e1 : submoduleMatrix_6 ℂ (𝔲.map (arithmeticActionIdentity_3 ℚ r₁ r)) = (submoduleMatrix_6 ℂ 𝔲).map (arithmeticActionIdentity_3 ℂ r₁ r) := by
    rw [submoduleMatrix_6, submoduleMatrix_6, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
    refine congrArg (fun f => Submodule.span ℂ (f '' _)) (funext fun S => Matrix.ext fun i j => ?_)
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [arithmeticActionIdentity_3]
  have e2 : ∀ (s : Pt (g₁ + r₁)) (T : Pt (g + r)) S, boundedDegreeMembership s (T + distBound_6 g S) = boundedDegreeMembership s T + distBound_6 (g₁ + g) (arithmeticActionIdentity_3 ℂ r₁ r S) :=
    fun s T S => by
      rw [← one_smul ℂ (distBound_6 g S), addIdentity_279, one_smul]
      congr 1
      ext i j
      obtain ⟨i | i, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g₁ r₁ g r).surjective j <;>
        rw [boundedDegreeMembership, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply] <;>
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [arithmeticActionIdentity_3, distBound_6, elimBoxEq]
  have hn' : SubmoduleSpanCondition (𝔲.map (arithmeticActionIdentity_3 ℚ r₁ r)) N₀ := mulVecLinInProof_5 (arithmeticActionIdentity_3 ℚ r₁ r) (fun i j => by
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    exacts [.inl fun A => by simp [arithmeticActionIdentity_3], .inl fun A => by simp [arithmeticActionIdentity_3], .inl fun A => by simp [arithmeticActionIdentity_3],
      .inr ⟨i, j, fun A => by simp [arithmeticActionIdentity_3]⟩]) hn fun A => exists_congr fun _ => and_congr_right' eq_comm
  refine fun 𝔥 X N h1 h2 => (addIffSubmoduleSubmodule_3 G l hu' hn' 𝔥 X N h1 h2).imp fun lieInProof_140 h => ⟨h.1, fun s hs T hT => ?_⟩
  have m := ((l.lieCondition g₁ r₁ g r).1 s T).1.2 ⟨hs, hT⟩
  rw [h.2 _ m, (((l.extInProof_3 _ _).2.2 _ m).2.2.2.2.2 _ hu').2.2.2, (((l.extInProof_3 _ _).2.2 _ hT).2.2.2.2.2 _ hu).2.2.2, e1]
  exact ⟨fun ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, b⟩ => ⟨_, ⟨S, a, rfl⟩, e2 s T S ▸ b⟩,
    fun ⟨_, ⟨S, a, rfl⟩, b⟩ => ⟨_, ⟨_, ⟨S, a, rfl⟩, rfl⟩, e2 s T S ▸ b⟩⟩

theorem degreeMemSubgroup (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (X : OptimalSubvarieties.B.RealDepData) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝒯 : Finset (Finset (toLexInProof g M))} (submoduleInProof_8 : OffMonoBaseVarTData g r M 𝒯) {𝔲 : Sub r}
    (Z : mvPowerSeries_2 g r M 𝔲) {γ : submoduleAddSubmonoid (g + r)} (hγ : baseVarInProof γ) : ∃ Z' : mvPowerSeries_2 g r M 𝔲, (∀ i, (Z'.β' i).degree = 4 * M * (Z.β' i).degree) ∧ ∀ δ ∈ subgroupInProof_5 g r M, ∀ T ∈ Z.idealMvPowerSeries ∩ Z.Z,
      arithmeticActionImpl (γ * δ).1 T ∈ Z'.idealMvPowerSeries ∩ Z'.Z := by
  obtain ⟨π, n, h2⟩ := X.arithmeticActionDistinct_3 hM hd hγ
  have h1 : ∀ k, ex (n k / (4 * M)) ^ (4 * M) = 1 := fun k => by
    have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [OptimalSubvarieties.B.powEqI, ← OptimalSubvarieties.B.mulEqPow (n k)]
    congr 1
    push_cast
    field_simp
  have e0 : 0 < 4 * M := by omega
  generalize 4 * M = e at h1 e0 ⊢
  have t := OptimalSubvarieties.N.mapDomainEqDegree (fun _ : Ox r => π) e
  refine ⟨⟨_, _, fun i => (t _).1.trans ((congrArg _ (Z.deg i)).trans (t _).1.symm), fun S hS a => Z.ind S hS fun i =>
    ⟨Z.deg i, fun S' b => mul_left_cancel₀ (Nat.cast_ne_zero.2 e0.ne') (((t _).2.1 fun o => inlIdentity o ⬝ᵥ S' *ᵥ inlIdentity o).symm.trans
      (((a i).2 S' b).trans ((t _).2.1 fun o => inlIdentity o ⬝ᵥ S' *ᵥ inlIdentity o)))⟩⟩, fun i => (t _).1, fun δ hδ T ⟨⟨a, b⟩, c⟩ => ?_⟩
  obtain ⟨d1, d2⟩ := (submoduleInProof_8.mem δ).1 hδ
  obtain ⟨u, -, d3⟩ := d2 T a
  obtain ⟨s, -, mulLePow⟩ := h2 _ (arithmeticActionMembership G l d1 a)
  rw [← arithmeticActionIdentity G l d1 hγ a, d3] at mulLePow
  have m := arithmeticActionMembership G l (baseVarInProof_5 l hγ d1) a
  have valuationIdentity_8 : ∀ k : elimAddCases g r M, co M (arithmeticActionImpl (γ * δ).1 T) (k.1, π k.2) ^ e = (s * u) ^ e * co M T k ^ e := fun k => by
    rw [mulLePow, Pi.smul_apply, smul_eq_mul, mul_pow, mul_pow, h1, mul_one, mul_pow, mul_pow, mul_assoc]
  have valueEqZero_18 : (s * u) ^ e ≠ 0 := fun z => ((submoduleInProof_8.off _ m).2 none).elim fun k hk => pow_ne_zero e hk (by
    simpa [z] using valuationIdentity_8 (none, π.symm k))
  have hPrimrecGtZip := fun β => (t β).2.2 _ _ _ valuationIdentity_8
  exact ⟨⟨m, fun i => ⟨(hPrimrecGtZip _).trans_ne (mul_ne_zero (pow_ne_zero _ valueEqZero_18) (pow_ne_zero _ (b i).1)), (hPrimrecGtZip _).trans_ne
    (mul_ne_zero (pow_ne_zero _ valueEqZero_18) (pow_ne_zero _ (b i).2))⟩⟩, m, funext fun i => (hPrimrecGtZip _).trans
      ((congrArg₂ (_ ^ · * · ^ e) (Z.deg i) (congrFun c.2 i)).trans (hPrimrecGtZip _).symm)⟩

end OptimalSubvarieties.hFMembershipIdentity
