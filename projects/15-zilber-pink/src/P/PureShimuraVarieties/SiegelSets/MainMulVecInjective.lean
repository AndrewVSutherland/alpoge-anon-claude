import P.PureShimuraVarieties.HermitianSymmetricDomains.Subring
import P.PureShimuraVarieties.LieLattices.MulVecNegCastInjective

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.N.A
open Module Submodule Filter Topology
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] [TopologicalSpace G] [FiniteDimensional ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ}
  {θ ex : G → G →ₗ[ℝ] G} {X : Set G} {p : G → ∀ r, (Fin r → G) → Prop} {T : G → G → G → Prop}
  {W : ℤ → Submodule ℝ G} {y : G}
def SubringLamCondition (𝔮 : Submodule ℝ G) (w : G) : Prop := w ∈ 𝔮 ∧ (∀ z ∈ 𝔮, SubalgebraInsertCondition z (ev w 2)) ∧
  ∀ v, (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0
omit [TopologicalSpace G] [FiniteDimensional ℝ G] in
theorem addEqZero_9 {w : G} (f : ∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) (v : G) :
    (ad w * (ad w + (2 : ℝ) • 1) * (ad w - 1) * (ad w + 1) * (ad w - (2 : ℝ) • 1)) v = 0 :=
  f (LinearMap.ker _) (fun c x a b => by
    simp only [LinearMap.mem_ker, End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
      LieAlgebra.ad_apply, lie_smul, lie_sub, lie_add, b]
    linear_combination (norm := module) a • x) trivial
namespace SubmoduleMvPolynomialCondition
variable (M : SubmoduleMvPolynomialCondition κ θ ex X p T)
include M
variable [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] {ι : Type} [Fintype ι] (bs : Basis ι ℝ G) (𝒰 : Ultrafilter G)
  {χ : G → Option ι → ℝ} {c C' : ℝ} (c0 : 0 < c) (h0 : ∀ y, χ y none = 1) {S : Submodule ℝ G} {z : G}
  (sub : ∀ u ∈ S, SubalgebraInsertCondition u S) (inlEqMvPolynomial : SubalgebraInsertCondition z S) (red : ∀ᶠ y in (𝒰 : Filter G), y ∈ X ∧ y - z ∈ S ∧ ((∀ i, 0 < χ y i) ∧
    (∀ i, c * matrixInProof_56 κ (θ y) (bs i) (bs i) ≤ χ y (some i)) ∧ ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ matrixInProof_56 κ (θ y) x x) ∧
    ∀ v (t ν : ℝ), 0 < t → matrixInProof_56 κ (θ y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → matrixInProof_56 κ (θ y) (bs i) v = 0) →
      ∀ i, bs.repr v i ^ 2 ≤ C' * ν * t)
include c0 h0 sub inlEqMvPolynomial red

variable [T2Space G]
theorem main' {Φ : Type} {ρ : Φ → G →+ G} {φ₁ : Φ} (R : SubmoduleMatrixCondition ρ φ₁) (zMod_4 : ∀ φ x i, bs.repr x i = 0 → bs.repr (ρ φ x) i = 0) :
    ∃ (x₀ E w : G) (r : ℕ) (U : ℕ → Submodule ℝ G) (s : ℕ → G) (O : ℕ → Set G) (B : ℝ), x₀ ∈ X ∧ x₀ - z ∈ S ∧
      ConstVarSaturationData (θ x₀) x₀ E w ∧
      (∀ P : Submodule ℝ G, (∀ (c : ℝ) x, c * (c ^ 2 - 4) * (c ^ 2 - 1) = 0 → ⁅w, x⁆ = c • x → x ∈ P) → ⊤ ≤ P) ∧
      Monotone U ∧ U 0 = ⊥ ∧ U r = ev w 2 ∧ (∃ a, SubringLamCondition (submoduleInProof_29 bs a 0) w ∧ ∀ k, recInl ρ (U k) ∧ ∃ w', U k = ev w' 2 ∧ SubringLamCondition (submoduleInProof_29 bs a 0) w') ∧ (∀ k < r, s k ∈ U (k + 1) ⊓ S ∧ s k ∉ U k ∧ O k ∈ 𝓝 (s k) ∧
        ∀ N ∈ U (k + 1), ∀ a : ℝ, 0 < a → a • N ∈ O k → N ∈ addSubgroupToAffine κ (θ x₀) x₀ w 0) ∧
      (∀ x ∈ X, ∀ N ∈ addSubgroupToAffine κ (θ x₀) x₀ w 0, ∃ y', T N x y' ∧ matrixInProof_56 κ (θ x) (y' + (2 : ℝ)⁻¹ • N) (y' + (2 : ℝ)⁻¹ • N) ≤ B) ∧
      ∀ (m : ℕ) (k : Fin m → ℕ) (c : Fin m → G →ₗ[ℝ] ℝ), (∀ j, k j < r ∧ 0 < c j (s (k j)) ∧ ∀ v ∈ U (k j) ⊓ S, c j v = 0) →
        ∀ R : ℝ, ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter G), ∃ x ∈ O, x ∈ X ∧ x - z ∈ S ∧ ∃ Y ∈ U r ⊓ S, (∀ j, R ≤ c j Y) ∧ T Y x y := by
  obtain ⟨a, ψ, x, x₀, m0, F, D, lim, a0, add, signIdentity, existsNumberFieldFinrank, subalgebraInProof_46⟩ := M.existsSubmoduleDual bs 𝒰 c0 h0 sub inlEqMvPolynomial red
  have P := M.existsFiniteDimensionalFinrank x₀ m0
  obtain ⟨r, e, b, valuationLtOne_3, O, E, analyticAtGtPolynomial, hb, e0, id⟩ := M.fieldIdentity R F D (fun b φ v m => bBound.2 fun i n =>
    bBound.1 m i fun k => n (zMod_4 φ v i k)) m0
  obtain ⟨l1, l2Impl⟩ := tendsto_nhdsWithin_iff.1 lim
  have z0 : x₀ - z ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto (l1.sub_const z) (existsNumberFieldFinrank.mono fun _ => And.left)
  have eSImpl := subalgebraInProof_46 x₀ m0 z0 r b e analyticAtGtPolynomial (fun i => ⟨(hb i).1, (hb i).2.2⟩) e0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → Finset (Fin r), ∀ k i, i ∈ σ k ↔ i.1 < k :=
    ⟨fun k => Finset.univ.filter fun i => i.1 < k, by simp⟩
  replace id := fun k => id (σ k) fun i u j v => ((hσ k i).1 u).trans_le (le_of_not_gt fun n => v ((hσ k j).2 n))
  have triImpl := fun k => O.triImpl P E (σ k)
  have finsuppAntidiagIffDegree : Monotone fun k => ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 := fun k k' h =>
    E.mono fun i u => (hσ k' i).2 (((hσ k i).1 u).trans_le h)
  have toFunFinsupp : ∀ k i, e i ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ↔ i.1 < k := fun k i => by
    rw [jMemSubmoduleMatrix, O.frameIdentity_4, (smul_left_injective ℝ (hb i).2.1).eq_iff, ← hσ]
    simp
  have sU : ∀ k, ∑ i ∈ σ k, e i ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := fun k =>
    ⟨jMemSubmoduleMatrix.2 (triImpl k).top, sum_mem fun i _ => eSImpl i⟩
  have sk : ∀ k (h : k < r), ∑ i ∈ σ (k + 1), e i = e ⟨k, h⟩ + ∑ i ∈ σ k, e i := fun k h => by
    rw [← Finset.sum_insert (by simp [hσ])]
    exact Finset.sum_congr (Finset.ext fun i => by simp only [hσ, Finset.mem_insert, Fin.ext_iff]; omega) fun _ _ => rfl
  have ok : ∀ k, SubringLamCondition (submoduleInProof_29 bs a 0) (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) := fun k => ⟨sum_mem fun i _ => smul_mem _ _
    (add_neg_cancel (b i) ▸ F.colIdentity _ _ _ (hb i).2.2.1 _ (hb i).2.2.2), (id k).1, addEqZero_9 fun _ => E.maximalIdealIdentity_2 _⟩
  obtain ⟨B, hB⟩ := M.algebIdentity m0 (triImpl r) F D (id r).1
  refine ⟨x₀, _, _, r, fun k => ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2, fun k => (-2 : ℝ) • ∑ i ∈ σ (k + 1), e i, fun k => _, B, m0,
    z0, triImpl r, fun P => E.maximalIdealIdentity_2 _, finsuppAntidiagIffDegree, ?_, rfl, ⟨a, ok r, fun k => ⟨(id k).2, _, rfl, ok k⟩⟩, fun k h => ⟨smul_mem _ _ (sU _), fun n => ?_,
      continuousMatrixMem P two_pos ((triImpl (k + 1)).mvPolynomialIdentity P), fun N u t t0 v => ?_⟩, hB, fun m k c hc R O hO => ?_⟩
  · refine eq_bot_iff.2 fun v h => ?_
    rw [jMemSubmoduleMatrix, frameInProof.submoduleSubmodule, Finset.sum_eq_zero fun i u => absurd ((hσ 0 i).1 u) (Nat.not_lt_zero _)] at h
    simpa using h.symm
  · rw [smul_mem_iff _ (by norm_num), sk k h, add_mem_cancel_right (sU k).1, toFunFinsupp] at n
    exact n.false
  · simpa [t0.ne'] using sumMembership_19 (N := fun _ : Unit => t • N) (fun _ => (triImpl (k + 1)).up P (triImpl r) (finsuppAntidiagIffDegree h) (v (smul_mem _ _ u)))
      fun _ => (inv_pos.2 t0).le
  obtain ⟨𝓕, n0, t1, t2, t3Impl⟩ : ∃ 𝓕 : Filter (G × G), 𝓕.NeBot ∧ Tendsto Prod.fst 𝓕 𝒰 ∧ Tendsto Prod.snd 𝓕 (𝓝 0) ∧
      ∀ᶠ q in 𝓕, q.2 ∈ submoduleInProof_29 bs a 0 ∧ x q.1 = ex q.2 x₀ := by
    refine ⟨(𝒰 ×ˢ 𝓝 0) ⊓ 𝓟 {q | q.2 ∈ submoduleInProof_29 bs a 0 ∧ x q.1 = ex q.2 x₀}, frequently_iff_neBot.1 (frequently_iff.2 fun h => ?_),
      tendsto_fst.mono_left inf_le_left, tendsto_snd.mono_left inf_le_left, mem_inf_of_right (mem_principal_self _)⟩
    obtain ⟨s, u, t, v, k⟩ := mem_prod_iff.1 h
    obtain ⟨y, ⟨Z, a1, a2, a3⟩, a4Impl⟩ := ((lim.eventually ((M.lt _ fun y h => matrixEqSubmodule (M.existsFiniteDimensionalFinrank y h) F D).1 x₀ m0 t v)).and u).exists
    exact ⟨(y, Z), k ⟨a4Impl, a2⟩, a1, a3⟩
  rw [← 𝒰.unique t1, eventually_map]
  have aevalMemSubmodule : ∀ i, b i ∈ Set.range a ∧ -b i ∈ Set.range a := fun i => ⟨bMemRange P.toAddSubgroupIsOpenDifferentiableOn F D _ _ (hb i).2.2 (hb i).2.1,
    bMemRange P.toAddSubgroupIsOpenDifferentiableOn F D _ _ (matrixNegEqZeroMem P.toAddSubgroupIsOpenDifferentiableOn (hb i).2.2) fun n => (hb i).2.1 (by rw [← P.sq (e i), n, map_zero])⟩
  have univPiFinset : ∀ᶠ q in 𝓕, ∀ k (i : Fin r), i.1 < k → ex q.2 (e i) ∈ ev (frameInProof.submoduleSubmodule e (θ x₀ ∘ e) (σ k)) 2 ⊓ S := by
    filter_upwards [t3Impl, t1.eventually existsNumberFieldFinrank] with q h1 h2 k i n
    refine ⟨M.subgroupInProof_5 _ _ ((id k).1 _ h1.1) _ ((toFunFinsupp k i).2 n), subalgebraInProof_46 _ (M.mem q.2 _ m0) (h1.2 ▸ h2.1) r b (fun i => ex q.2 (e i)) analyticAtGtPolynomial
      (fun i => ⟨(hb i).1, M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (hb i).2.2⟩) ?_ i⟩
    simpa only [map_sub, map_sum, map_add, M.mapAddMapSmulEq] using M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) e0
  have ltOfLeOfNeSubAddCancel := eventually_all.2 fun j => (lead (τ := fun q i => ψ q.1 (b i)) (γ := fun q i => -2 * c j (ex q.2 (e i)))
    (k := ⟨k j, (hc j).1⟩) (by simpa only [(add _).1, sub_zero, Function.comp_def] using (signIdentity _ (aevalMemSubmodule _).1 _ ⟨none, a0⟩ (hb _).1).comp t1)
    (fun i h => (signIdentity _ (aevalMemSubmodule _).1 _ (aevalMemSubmodule i).1 (analyticAtGtPolynomial h)).comp t1) (fun i => ((((c j).continuous_of_finiteDimensional.comp
      (M.cont (e i))).tendsto 0).comp t2).const_mul _) (fun i h => univPiFinset.mono fun q u => by
        rw [(hc j).2.2 _ (u _ i h), mul_zero]) (by
      simpa only [sk _ (hc j).1, map_smul, map_add, (hc j).2.2 _ (sU _), add_zero, Function.comp_apply, M.valueNeZero_15, smul_eq_mul]
        using (hc j).2.1)).eventually_ge_atTop R
  filter_upwards [t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, t1.eventually existsNumberFieldFinrank, t1.eventually (l1.eventually hO), t1.eventually l2Impl]
    with q h1 h2 h3 ⟨h4, g, g1, g2⟩ h5 h6Impl
  have k := M.matrixEqExp q.2 _ _ _ (M.mulIdentityCard x₀ m0 r e (fun i => Real.exp (ψ q.1 (b i))) valuationLtOne_3 fun i => Real.exp_pos _)
  refine ⟨_, h5, h6Impl, h4, ex q.2 (∑ i, (-2 * (Real.exp (ψ q.1 (b i)) - 1)) • e i), ?_, fun j => (h3 j).trans_eq ?_, ?_⟩
  · simp only [map_sum, map_smul]
    exact sum_mem fun i _ => smul_mem _ _ (h2 r i i.2)
  · simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1.2] at g1 g2 ⊢
  convert k using 1
  have u0 := g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) e0)
  have u1 := fun i => g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (hb i).2.2)
  have primrecGtUnpair := fun i => g2 _ _ (M.subgroupMemComapMem (F.subgroupInProof_5 h1.1) (matrixNegEqZeroMem P.toAddSubgroupIsOpenDifferentiableOn (hb i).2.2))
  have primrecSucc : ∀ i, ψ q.1 (-b i) = -ψ q.1 (b i) := fun i => by
    have := (add q.1).2 _ (aevalMemSubmodule i).1 _ (aevalMemSubmodule i).2 ⟨none, by simpa using a0⟩
    rw [add_neg_cancel, (add _).1] at this
    linarith
  simp only [map_sub, map_sum, map_add, map_smul, u1, primrecGtUnpair, primrecSucc, ← g1, (add _).1, Real.exp_zero, one_smul, Real.exp_neg,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib] at u0 ⊢
  linear_combination (norm := abel) u0
end SubmoduleMvPolynomialCondition
end PureShimura.N.A
namespace PureShimura.N.endInProof
open Matrix Complex Filter Topology PureShimura.L
open NormedSpace (exp)
def TwoFamGenSymData (D : Dt) (B : ℝ) (Y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∀ x ∈ D.X, ∃ y, D.subringInProof_7 (I • comapIdentity Y) x y ∧ (y + (2 : ℝ)⁻¹ • Y) ⬝ᵥ D.summableGtExp x *ᵥ (y + (2 : ℝ)⁻¹ • Y) ≤ B
variable {D : Dt} {m : ℕ} {N : Fin m → MatrixMvPolynomialCondition D.n ℤ}
theorem existsBasisRepr (s2 : SiegelModularVarieties.S2Impl) (P : memPts D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (MatrixMvPolynomialCondition D.n ℝ))
    (χ : MatrixMvPolynomialCondition D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ x i, bs.repr x i = (idealIdentity ℝ P⁻¹ *ᵥ x) i) ∧ (∀ φ x i, bs.repr x i = 0 → bs.repr (matrixZMod D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.KillingFormToSubmoduleCondition P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, b1Impl, b2Impl⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (MatrixMvPolynomialCondition D.n ℝ), (∀ x i, bs.repr x i = (idealIdentity ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = idealIdentity ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (idealIdentityIdentity P).1 (idealIdentityIdentity P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.KillingFormToSubmoduleCondition P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, b1Impl, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : idealIdentity ℝ P⁻¹ = matrixInProof_4 (idealIdentity ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [b1Impl, e] at h ⊢
    refine (congrFun ((matrixIdentity_8 _ _).trans (congrArg isAdicCompleteIdeal (matrixIdentity_24 φ _ x).symm)) i).trans ?_
    rw [isAdicCompleteIdeal, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.matrixInProof_56 (mvPolynomialIff D) (matrixGtEval D y) (idealIdentity ℝ P *ᵥ a) v = a ⬝ᵥ ((idealIdentity ℝ P)ᵀ * D.summableGtExp y * idealIdentity ℝ P) *ᵥ idealIdentity ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [idealIdentity_4, mulVec_mulVec, mul_assoc, (idealIdentityIdentity P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have k1Impl := fun v => k (idealIdentity ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (idealIdentity ℝ P), (idealIdentityIdentity P).1, one_mulVec] at k1Impl
  simp only [b1Impl, b2Impl]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (k1Impl x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((k1Impl v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (idealIdentity ℝ P⁻¹), (idealIdentityIdentity P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (idealIdentity ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

theorem denProdPos : DifferentiableAtMatrixCondition D := zilberPinkConjectureEqToL specInProof_9 connectedComponentInSubsetMatrix logSym AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity
  (HasStrictFDerivAtExpZeroMapExpTheory.valuationLtOne_13 continuousContinuous comapIdentityConnectedComponentIn (MatchScalarsInterMemTheory.fixedFieldMemIcc continuousContinuous comapIdentityConnectedComponentIn) AddMonoidHomLeftExpContinuousTheory.isNilpotentIdentity)
section
variable {x₀ E w : MatrixMvPolynomialCondition D.n ℝ} (M : DifferentiableAtMatrixCondition D) (m0 : x₀ ∈ D.X) (T : A.ConstVarSaturationData (matrixGtEval D x₀) x₀ E w)
include M m0 T
variable (hN : ∀ j, isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.ev w 2)
include hN
theorem mulIdentity_679 (i j k : Fin m) : ad D.L ℤ (N i) *ᵥ N j = 0 ∧ ad D.L ℤ (N i) * ad D.L ℤ (N j) * ad D.L ℤ (N k) = 0 := by
  have a : ad D.L ℝ _ *ᵥ _ = 0 := T.differentiableOnIdentity (hN i) (hN j)
  have b := (t3Impl M m0 T (hN i) (hN j) (hN k)).1
  rw [subringExtEqCastHom, subringExtEqCastHom, subringExtEqCastHom, ← map_mul, ← map_mul] at b
  rw [subringExtEqCastHom, show isAdicCompleteIdeal (zeroLocusGt (N j)) = Int.castRingHom ℝ ∘ N j from funext fun _ => Rat.cast_intCast _] at a
  exact ⟨funext fun p => Int.cast_eq_zero.1 (((Int.castRingHom ℝ).map_mulVec _ _ p).trans (congrFun a p)),
    Matrix.ext fun p q => (Int.cast_eq_zero (α := ℝ)).1 (congrFun (congrFun b p) q)⟩

variable {B : ℝ} (valuationLtOne : ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) → TwoFamGenSymData D B (∑ j, t j • isAdicCompleteIdeal (zeroLocusGt (N j))))
include valuationLtOne
theorem pos' (ev : ExpSubmoduleCondition) (z : Fin m → ℂ) (h : ∀ j, 0 ≤ (z j).im) : ∀ x ∈ D.X, ∃ y, D.subringInProof_7 (∑ j, z j • fun i => (N j i : ℂ)) x y := by
  intro x hx
  have a : ∑ j, (z j).re • isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.ev w 2 := sum_mem fun j _ => Submodule.smul_mem _ _ (hN j)
  have b : ∑ j, (z j).im • isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.ev w 2 ∧ _ := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), valuationLtOne _ h⟩
  rw [instMaxInProof_2]
  generalize ∑ j, (z j).re • isAdicCompleteIdeal (zeroLocusGt (N j)) = S at a
  generalize ∑ j, (z j).im • isAdicCompleteIdeal (zeroLocusGt (N j)) = Y at b
  obtain ⟨y, k, -⟩ := b.2 x hx
  have c : ad D.L ℂ (comapIdentity S) *ᵥ comapIdentity Y = 0 := (comapIdentityIdentity_4 S Y).trans ((congrArg comapIdentity (T.differentiableOnIdentity a b.1)).trans (map_zero (ofRealAmToLinearMap _)))
  have e : D.e2 (comapIdentity S + I • comapIdentity Y) = D.e2 (comapIdentity S) * D.e2 (I • comapIdentity Y) := (congrArg toFunInvFun_2 (addIdentity_2 _ _)).trans (addEqMul_5
    (sub_eq_zero.1 (by rw [← mulIdentity_3, mulVec_smul, c, smul_zero, valueEqZero]))
    (by simp only [matrixMapSmulEq, Matrix.mul_smul, Matrix.smul_mul, (t3Impl M m0 T a b.1 b.1).2, smul_zero])
    (by simp only [matrixMapSmulEq, Matrix.mul_smul, (t3Impl M m0 T a a b.1).2, smul_zero]))
  have := expOfReal (g := D.e2 (I • comapIdentity Y)) k S
  rw [(ev.2 D).2 S ((pow_three' _).trans (t3Impl M m0 T a a a).1), ← e] at this
  exact ⟨_, this⟩

theorem sumGtNorm (auImpl : SubfieldCountableCondition) (measurableGtMvPolynomial : ElimValuationSubringCondition) {K : Set (MatrixMvPolynomialCondition D.n ℝ)} (cp : IsCompact K ∧ K ⊆ D.X) : ∃ B : ℝ, ∀ t : Fin m → ℝ, (∀ j, 0 ≤ t j) →
    ∀ x ∈ K, ∀ y, D.subringInProof_7 (∑ j, (I * t j) • fun i => (N j i : ℂ)) x y → ‖y + ∑ j, (t j / 2) • fun i => (N j i : ℝ)‖ ≤ B := by
  obtain ⟨c, c0, hc⟩ := measurableGtMvPolynomial D K cp.2 cp.1
  refine ⟨√(B / c), fun t h x hx y k => (le_abs_self _).trans (Real.abs_le_sqrt ((le_div_iff₀' c0).2 ((hc x hx _).trans ?_)))⟩
  have b : ∑ j, t j • isAdicCompleteIdeal (zeroLocusGt (N j)) ∈ A.ev w 2 ∧ True := ⟨sum_mem fun j _ => Submodule.smul_mem _ _ (hN j), trivial⟩
  obtain ⟨y', k', q⟩ := valuationLtOne t h x (cp.2 hx)
  rw [existsEqNegOfNatSmul] at k
  obtain rfl := (((auImpl D).2.2 x (cp.2 hx)).2.2.2 _ y ((auImpl D).1 _ (by
    rw [matrixMapSmulEq, smul_pow, pow_three' (ad D.L ℂ _), (t3Impl M m0 T b.1 b.1 b.1).2, smul_zero])) k).1 y' k'
  rwa [show (∑ j, (t j / 2) • fun i => (N j i : ℝ)) = (2 : ℝ)⁻¹ • ∑ j, t j • isAdicCompleteIdeal (zeroLocusGt (N j)) from
    funext fun i => by simp [isAdicCompleteIdeal, zeroLocusGt, Finset.mul_sum, div_eq_inv_mul, mul_assoc]]

end
def TotalDegreeValuationSubringCondition (D : Dt) (w : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ x₀ ∈ D.X, AutomorphicForms.G.ConstVarSaturationData D.L x₀ ((2 : ℝ)⁻¹ • w) ∧ ∃ E, A.ConstVarSaturationData (matrixGtEval D x₀) x₀ E w
theorem existsSubmoduleIdealIdentity (P : memPts D.n) {c : ℝ} (c0 : 0 < c) (𝒰 : Ultrafilter (MatrixMvPolynomialCondition D.n ℝ)) (h : ∀ᶠ y in (𝒰 : Filter _), D.KillingFormToSubmoduleCondition P c y) :
    ∃ (J : Set (Fin D.n)) (𝔮 : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) (m : ℕ) (w : Option (Fin m) → MatrixMvPolynomialCondition D.n ℝ) (S : Fin m → MatrixMvPolynomialCondition D.n ℝ)
      (C : Set (MatrixMvPolynomialCondition D.n ℝ)) (B : ℝ), (∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (idealIdentity ℝ P⁻¹ *ᵥ x) i = 0) ∧ m ≤ D.n ∧ TotalDegreeValuationSubringCondition D (w none) ∧
      (∀ o, A.SubringLamCondition 𝔮 (w o) ∧ A.ev (w o) 2 ≤ A.ev (w none) 2 ∧ ∃ V, submoduleInProof_2 V = A.ev (w o) 2) ∧
      (∀ j, S j ∈ A.ev (w (some j)) 2 ∧ ∀ᶠ Y in 𝓝 (S j), Y ∈ A.ev (w (some j)) 2 → Y ∈ C) ∧
      (∀ (κ : Type) [Fintype κ] (Y : κ → MatrixMvPolynomialCondition D.n ℝ) (t : κ → ℝ), (∀ k, Y k ∈ C) → (∀ k, 0 ≤ t k) → TwoFamGenSymData D B (∑ k, t k • Y k)) ∧
      ∀ᶠ y in (𝒰 : Filter _), ∃ x ∈ D.X, ‖x‖ ≤ B ∧ ∃ t : Fin m → ℝ, (∀ j, 0 ≤ t j) ∧ D.subringInProof_7 (I • comapIdentity (∑ j, t j • S j)) x y := by
  have M : DifferentiableAtMatrixCondition D := denProdPos
  obtain ⟨φ, R⟩ := rtImpl (D := D)
  obtain ⟨bs, χ, C, b1Impl, zMod_4, h0, fractionRingAlgebraMap⟩ := existsBasisRepr SiegelModularVarieties.hcMin_2 P c0
  obtain ⟨x₀, E, w, r, V, s, O, B, m0, -, T, f5, finsuppAntidiagIffDegree, v0, vr, ⟨a, ok, finrankIdentity_2⟩, hs, valuationLtOne, fin⟩ := M.main' bs 𝒰 c0 h0 (S := ⊤) (z := 0)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) (h.mono fun y k => ⟨k.1, trivial, fractionRingAlgebraMap y k⟩) R zMod_4
  obtain ⟨p1, p2, -, primrecGtPair⟩ := T.evalIffAeval (M.existsFiniteDimensionalFinrank x₀ m0) rfl f5
  choose finrankIdentity_2 u u1 primrecGtUnpair using finrankIdentity_2
  have e := fun k => submoduleEqS_2 (finrankIdentity_2 k)
  obtain ⟨m, N, k, c, a1, a2, a3⟩ := ContinuousSmulEventuallyMemNhdsIffTheory.coneImpl _ r (fun k => constantCoeffEqAdd (V k)) s (fun k => interior (O k)) (fun _ _ u _ v => finsuppAntidiagIffDegree u v)
    (le_bot_iff.1 (submoduleIff_2.1 ((e 0).le.trans (v0.le.trans bot_le)))) fun i u =>
      ⟨(e _).ge (hs i u).1.1, fun n => (hs i u).2.1 ((e _).le n), interior_mem_nhds.2 (hs i u).2.2.1⟩
  refine ⟨{i | a (some i) < 0}, A.submoduleInProof_29 bs a 0, m, fun o => o.elim w fun j => u (k j + 1), fun j => isAdicCompleteIdeal (zeroLocusGt (N j)), A.addSubgroupToAffine (mvPolynomialIff D) (matrixGtEval D x₀) x₀ w 0,
    max B (‖x₀‖ + 1), fun x => A.bBound.trans (forall_congr' fun i => by rw [b1Impl, ← not_lt]; exact not_imp_not), by
      simpa using a1.fintype_card_le_finrank, ⟨x₀, m0, ⟨yMemPts m0, p1, ?_, mulVec_injective (funext fun v => ?_)⟩, E, T⟩,
    fun o => o.rec ⟨ok, le_rfl, _, (e r).trans vr⟩ fun j => ⟨primrecGtUnpair _, (u1 _).ge.trans ((finsuppAntidiagIffDegree (a2 j).1).trans vr.le), _, (e _).trans (u1 _)⟩,
    fun j => ⟨(u1 _).le (a2 j).2.1, ?_⟩, fun κ _ Y t hY ht x hx => (valuationLtOne x hx _ (A.sumMembership_19 hY ht)).imp fun y q =>
      ⟨q.1, ((idealIdentity_4 _ _ _).ge.trans q.2).trans (le_max_left _ _)⟩, (fin _ k c (fun j => ⟨(a2 j).1, (a2 j).2.2.2.1,
        fun v u => (a2 j).2.2.2.2 v ((e _).ge u.1)⟩) 0 _ (Metric.closedBall_mem_nhds x₀ one_pos)).mono
      fun y ⟨x, u1, primrecGtUnpair, _, Y, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ => ⟨x, primrecGtUnpair, (norm_le_of_mem_closedBall u1).trans (le_max_right _ _), _, hNLeT_2,
        a3 Y ((e _).ge u4.1) ▸ hSupportEqSumLeCardNsmul⟩⟩
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    exact p2
  · simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, pow_two, one_mulVec, zero_mulVec]
    exact primrecGtPair v
  · obtain ⟨t, t0, q⟩ := (a2 j).2.2.1
    exact ((continuous_const_smul t).continuousAt.eventually (mem_interior_iff_mem_nhds.1 q)).mono fun Y a b =>
      (hs _ (a2 j).1).2.2.2 Y ((u1 _).ge b) t t0 a
end PureShimura.N.endInProof
namespace PureShimura.AutomorphicForms.G
open Matrix Filter Topology PureShimura.L NormedSpace
theorem existsMatrixSubmodule_2 {D : Dt} {x h : MatrixMvPolynomialCondition D.n ℝ} (t : ConstVarSaturationData D.L x h) {X : MatrixMvPolynomialCondition D.n ℚ} (hX : isAdicCompleteIdeal X ∈ zzImpl D.L h)
    (e : ∀ u ∈ submoduleInProof_3 D.L h 1, ad D.L ℝ (isAdicCompleteIdeal X) *ᵥ u = u) : ∃ π : Fin 5 → FlipCondition D.n ℚ,
    (∀ E : Fin 5 → FlipCondition D.n ℝ, (∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (isAdicCompleteIdeal X) * E i = (mulEqZero i : ℝ) • E i) ↔ E = fun i => matrixInProof_4 (π i)) ∧
    (∀ u, isAdicCompleteIdeal u ∈ submoduleInProof_3 D.L h 1 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.subsemiringDep D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  have hx := t.mem
  obtain ⟨g, g', hg, eg, eXImpl⟩ := t.cjImpl hX e
  have hSubEqGam := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := mulEqOneCommMatrix (hg.pts eg hx).2 (matrixIdentity_240 (h := isAdicCompleteIdeal X) (hg.pts eg hx) (by
    rw [eXImpl, hg.matrixInProof_21 eg, mulVec_mulVec, mul_assoc, hSubEqGam, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = mulEqZero i := fun s m => by
    obtain ⟨v, v0, hvImpl⟩ := c.mulEqDiagonal_2 s m
    have h2 := (hg.fderivIdentity eg).colIdentity (isAdicCompleteIdeal X) v
    rw [hvImpl, mulVec_smul, eXImpl, mulVec_mulVec h, hSubEqGam, one_mulVec] at h2
    exact t.existsIdealMvPolynomial (addLeN.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (mulEqZero i) • c.E (mulEqZero i) := fun f =>
    (c.ext f (∑ i, f (mulEqZero i) • fun x : ℝ => if x = mulEqZero i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [injectiveInProof_92.eq_iff]).trans (by simp only [map_sum, map_smul, subalgebraValuationSubring.E])
  let ι : FlipCondition D.n ℚ →+* FlipCondition D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have smImpl : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (mulEqZero i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((mulEqZero i - mulEqZero j)⁻¹ : ℚ) : ℝ) • (id - (mulEqZero j : ℝ) • 1)) fun j _ =>
        ⟨(mulEqZero i - mulEqZero j)⁻¹ • (ad D.L ℚ X - mulEqZero j • 1), by
          show _ = c.F _
          rw [smImpl, map_sub, smImpl, map_one, map_smul, map_sub, map_smul, map_one, c.id, matrixIdentity_12]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (mulEqZero i : ℝ) - mulEqZero j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (injectiveInProof_92.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (injectiveInProof_92.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun E => ⟨fun ⟨a, b⟩ => funext fun i => mulVec_injective (funext fun v => ?_), ?_⟩, fun u ha => ?_, inj ?_,
    fun i j => inj ?_, fun s s0 => ?_⟩
  · have k : ∀ j, ad D.L ℝ (isAdicCompleteIdeal X) *ᵥ E j *ᵥ v = (mulEqZero j : ℝ) • E j *ᵥ v := fun j => by rw [mulVec_mulVec, b, smul_mulVec]
    have := congrArg (c.E (mulEqZero i) *ᵥ · *ᵥ v) a
    simp only [sum_mulVec, mulVec_sum, one_mulVec] at this
    rw [show matrixInProof_4 (π i) = _ from hπ i, ← this, Finset.sum_eq_single i (fun j _ n =>
      c.valueEqZero_187 (k j) (Rat.cast_injective.ne (injectiveInProof_92.ne n))) (by simp), c.vIdentity_9 (k i)]
  · rintro rfl
    refine ⟨?_, fun i => mulVec_injective (funext fun v => ?_)⟩
    · rw [← map_one c.F, hF]
      exact Finset.sum_congr rfl fun i _ => (hπ i).trans (one_smul _ _).symm
    · beta_reduce
      rw [← mulVec_mulVec, smul_mulVec, show matrixInProof_4 (π i) = _ from hπ i, c.mulVecMulVecSmulMulVecEq]
  · have := c.vIdentity_9 (a := mulEqZero 4) ((e _ ha).trans (by rw [show mulEqZero 4 = 1 by norm_num [mulEqZero], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from matrixIdentity_8 _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, subalgebraValuationSubring.E, subalgebraValuationSubring.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, injectiveInProof_92.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := expMembership_2 D ((-2 * Real.log s) • isAdicCompleteIdeal X)
  rw [matrixMapSmulEq, show (-2 * Real.log s) • ad D.L ℝ (isAdicCompleteIdeal X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smImpl, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [mulEqZero, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (isAdicCompleteIdeal z)
    rw [show ι α *ᵥ _ = _ from matrixIdentity_8 _ _, matrixIdentity_12, matrixIdentity_12] at this
    rw [map_mul, map_mul]
    exact this

end PureShimura.AutomorphicForms.G
