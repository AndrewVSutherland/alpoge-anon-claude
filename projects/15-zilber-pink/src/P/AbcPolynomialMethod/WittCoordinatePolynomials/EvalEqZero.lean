module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PowAddMulLeAddPowNsmulNonneg

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

private theorem cardStrictBound_2 (hw : ∀ v, 0 < w v) : (0 : ℝ) < (Fintype.card σ).factorial * ∏ v, w v :=
  mul_pos (by exact_mod_cast Nat.factorial_pos _) (Finset.prod_pos fun v _ => hw v)

theorem finsuppBound_2 (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  BinaryPolynomialTotalDegreeCondition_3.logBound_103 hw T

theorem cardLeFinsupp (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have h := BinaryPolynomialTotalDegreeCondition_3.cardPos_4 hw Finset.univ T hT
  rw [BinaryPolynomialTotalDegreeCondition_3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [div_le_iff₀ (cardStrictBound_2 hw), mul_comm]

theorem finsuppLeCard (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have h := BinaryPolynomialTotalDegreeCondition_3.cardNonneg_2 hw Finset.univ T hT
  rw [BinaryPolynomialTotalDegreeCondition_3.ptsEqFinsupp, Finset.card_univ] at h
  rwa [le_div_iff₀ (cardStrictBound_2 hw), mul_comm]

end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

def evalEqZero_8 (v : elimInr dep) : elimInr dep :=
  ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem vIdentity_10 (v : elimInr dep) : evalEqZero_8 (evalEqZero_8 v) = v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  exact Subtype.ext (by simp only [evalEqZero_8, Prod.mk.injEq, true_and]; omega)

private theorem finsuppIdentity_6 {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) := by
  rw [Finsupp.mapDomain, map_finsuppSum]
  simp [Finsupp.weight_single]

omit [Fintype ι] [DecidableEq ι] in
private theorem powEqMul_114 (ω : ι → ℝ) (v : elimInr dep) :
    ω (evalEqZero_8 v).1.1 / (p : ℝ) ^ (evalEqZero_8 v).1.2 = ω v.1.1 * natDegreeBound p v := by
  obtain ⟨⟨l, k⟩, hk⟩ := v
  dsimp at hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1 - k) * (p : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  simp only [evalEqZero_8, natDegreeBound, e]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomainIdentity_2 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    finsuppWeight p ω (a.mapDomain evalEqZero_8) = asIdealEqP p ω a := by
  rw [finsuppWeight, finsuppIdentity_6, asIdealEqP, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v _ => by rw [powEqMul_114]

omit [Fintype ι] [DecidableEq ι] in
private theorem depIdentity_72 (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : ProjectiveVarietiesCondition dep | P (asIdealEqP p ω a) (asIdealEqP p ω' a)}.ncard =
      {a : ProjectiveVarietiesCondition dep | P (finsuppWeight p ω a) (finsuppWeight p ω' a)}.ncard := by
  have hff : ∀ a : ProjectiveVarietiesCondition dep, (a.mapDomain evalEqZero_8).mapDomain evalEqZero_8 = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show evalEqZero_8 ∘ evalEqZero_8 = id from funext vIdentity_10, Finsupp.mapDomain_id]
  have e : {a : ProjectiveVarietiesCondition dep | P (asIdealEqP p ω a) (asIdealEqP p ω' a)} =
      (·.mapDomain evalEqZero_8) ⁻¹' {a | P (finsuppWeight p ω a) (finsuppWeight p ω' a)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mapDomainIdentity_2]
  rw [e, Set.ncard_preimage_of_injective_subset_range (Function.LeftInverse.injective hff)
    fun a _ => ⟨_, hff a⟩]

private theorem finrankEqNcard_2 {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard := by
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport K s), Nat.card_coe_set_eq]

private theorem restrictSupportIdentity {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) := by
  ext Q
  simp only [Submodule.mem_inf, mem_restrictSupport_iff, Set.subset_inter_iff]

omit [DecidableEq ι] in
private theorem depStrictBound (N : ℝ) : {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.Finite :=
  (depBound_4 (p := p) N).subset fun _ (ha : asIdealEqP p 1 _ < N) => ha.le

omit [DecidableEq ι] in
private theorem finrankIdentity_43 (N : ℝ) (M : Submodule K (idealMvPowerSeries K dep)) :
    Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) + Module.finrank K (natDegreeEqPolynomial p dep K N M) =
      Module.finrank K (submoduleDep_5 p dep K N) := by
  have hc : M.comap (submoduleDep_5 p dep K N).subtype = (submoduleDep_5 p dep K N ⊓ M).comap (submoduleDep_5 p dep K N).subtype := by
    rw [Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  rw [natDegreeEqPolynomial, ← Subspace.finrank_add_finrank_dualAnnihilator_eq (M.comap (submoduleDep_5 p dep K N).subtype)]
  congr 1; rw [hc]
  exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq.symm

omit [DecidableEq ι] in
private theorem finrankEqDep_5 {N : ℝ} {M : Submodule K (idealMvPowerSeries K dep)} {s : Set (ProjectiveVarietiesCondition dep)}
    (h : Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) =
      Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (natDegreeEqPolynomial p dep K N M) = ({a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} \ s).ncard := by
  have h1 := finrankIdentity_43 (p := p) N M
  have h2 : Module.finrank K ↥(submoduleDep_5 p dep K N) = {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard :=
    finrankEqNcard_2 _
  have h3 : Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ restrictSupport K s) =
      ({a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} ∩ s).ncard := by
    rw [submoduleDep_5, submoduleDep_6, restrictSupportIdentity, finrankEqNcard_2]
  have h4 := Set.ncard_inter_add_ncard_sdiff_eq_ncard {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N} s
    (depStrictBound N)
  omega

private theorem finrankIdentity_50 {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  let e : V ≃ₗ[K] V := LinearEquiv.ofLinearMap g f (LinearMap.ext hgf) (LinearMap.ext hfg)
  have hm : (U ⊓ M).map (e : V →ₗ[K] V) = U ⊓ M.comap f := by
    ext x
    rw [Submodule.mem_map_equiv]
    exact ⟨fun h => ⟨hgf x ▸ hg _ h.1, h.2⟩, fun h => ⟨hf x h.1, h.2⟩⟩
  rw [← hm, LinearEquiv.finrank_map_eq]

private theorem finrankIdentity_35 (N : ℝ) (y : Pt p ι K) (M : Submodule K (idealMvPowerSeries K dep)) :
    Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M.comap (algebraicIndependentEqZero dep K y).toLinearMap) =
      Module.finrank K ↥(submoduleDep_5 p dep K N ⊓ M) := by
  have h1 : ∀ z : Pt p ι K, ∀ Q, algebraicIndependentEqZero dep K z (algebraicIndependentEqZero dep K (-z) Q) = Q := fun z Q => by
    rw [← trdegIdentity_2, add_neg_cancel, depEqAlgHom, AlgHom.id_apply]
  have hnn : ∀ l, (0 : ℝ) ≤ (1 : ι → ℝ) l := fun _ => zero_le_one
  refine finrankIdentity_50 (g := (algebraicIndependentEqZero dep K (-y)).toLinearMap) (h1 y) (fun Q => ?_)
    (fun _ => depMembership_16 hnn y) (fun _ => depMembership_16 hnn (-y)) M
  have h2 := h1 (-y) Q
  rw [neg_neg] at h2
  exact h2

theorem finrankEqDep_4 (N : ℝ) :
    Module.finrank K (submoduleDep_6 p dep K 1 N) = {a : ProjectiveVarietiesCondition dep | asIdealEqP p 1 a < N}.ncard :=
  finrankEqNcard_2 _

theorem finrankEqDep_2 (N : ℝ) :
    Module.finrank K (DualSubmoduleDepCarrier p dep K N) = {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N}.ncard := by
  rw [show Module.finrank K (DualSubmoduleDepCarrier p dep K N) = Module.finrank K (submoduleDep_5 p dep K N) from
    Subspace.dual_finrank_eq, submoduleDep_5, finrankEqDep_4]
  exact depIdentity_72 1 1 fun x _ => x < N

theorem finrankEqDep (N : ℝ) (y : Pt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (natDegreeEqPolynomial p dep K N (submoduleDep_4 dep K y ω θ)) =
      {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N ∧ finsuppWeight p ω a ≤ θ}.ncard := by
  rw [finrankEqDep_5 (M := submoduleDep_4 dep K y ω θ) (s := {a | θ < asIdealEqP p ω a})
    (finrankIdentity_35 N y (submoduleDep_7 p dep K ω θ))]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (depIdentity_72 1 ω fun x z => x < N ∧ z ≤ θ)

theorem finrankEqDep_3 (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (natDegreeEqPolynomial p dep K N (submoduleDep_6 p dep K τ γ)) =
      {a : ProjectiveVarietiesCondition dep | finsuppWeight p 1 a < N ∧ γ ≤ finsuppWeight p τ a}.ncard := by
  rw [finrankEqDep_5 (M := submoduleDep_6 p dep K τ γ) (s := {a | asIdealEqP p τ a < γ}) rfl]
  exact (congrArg Set.ncard (Set.ext fun a => by simp [not_lt])).trans
    (depIdentity_72 1 τ fun x z => x < N ∧ γ ≤ z)

theorem cardLeFinrank_2 {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N)
    (hb : (Fintype.card (elimInr dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (elimInr dep) * Module.finrank K (DualSubmoduleDepCarrier p dep K N) ≤
      Module.finrank K (submoduleDep_6 p dep K 1 (θ * N)) := by
  set w : elimInr dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * natDegreeBound p v
  have hw : ∀ v, 0 < w v := fun v => by simpa [w] using valuePos_16 (p := p) v
  have hs : 0 ≤ ∑ v, w v ∧ ∑ v, w v ≤ N := by
    refine ⟨Finset.sum_nonneg fun v _ => (hw v).le,
      (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_).trans (by simpa using hb)⟩
    simpa [w] using oneBound_93 (p := p) v
  have hA : (Module.finrank K (DualSubmoduleDepCarrier p dep K N) : ℝ) ≤
      {a : ProjectiveVarietiesCondition dep | Finsupp.weight w a ≤ N}.ncard := by
    rw [show Module.finrank K (DualSubmoduleDepCarrier p dep K N) = Module.finrank K (submoduleDep_5 p dep K N) from
      Subspace.dual_finrank_eq, submoduleDep_5, finrankEqDep_4]
    exact_mod_cast Set.ncard_le_ncard (fun a (ha : asIdealEqP p 1 a < N) => ha.le)
      (finsuppBound_2 hw N)
  rw [finrankEqDep_4]
  set b := Fintype.card (elimInr dep)
  have hc := (cardStrictBound_2 hw).le
  calc _ ≤ (θ / 2) ^ b * ((2 * N) ^ b / (b.factorial * ∏ v, w v)) := by
        gcongr
        exact (hA.trans (finsuppLeCard hw hN.le)).trans (by gcongr <;> linarith)
    _ = (θ * N) ^ b / (b.factorial * ∏ v, w v) := by
        rw [mul_div_assoc', ← mul_pow]
        congr 2
        ring
    _ ≤ _ := cardLeFinsupp hw (mul_pos hθ hN)

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
