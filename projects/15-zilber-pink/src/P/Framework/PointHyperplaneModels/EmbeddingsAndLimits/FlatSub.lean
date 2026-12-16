module
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Indep
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.FlatMap
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open BinaryForms SubmoduleSystem FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem mulEqSubmodule_2 {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (arithmeticAction W t) ⊤ := by
  classical
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (arithmeticAction W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [arithmeticActionEqSum, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [arithmeticActionEqSum, t, L, Finset.sum_apply]

theorem iffAndCongrSwap {M : SubmoduleSystem.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.pi fun _ => S).1 ∧ x ∈ (Sub.comap _ (Sub.pi fun _ => T)).1 ↔ _
  refine and_congr Sub.submoduleSystemIff (Sub.submoduleSystemIffArithmeticAction.trans (Sub.submoduleSystemIff.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : FiniteMassSubmoduleSystem.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def matrixInProof_679 (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem arithmeticActionIdentity_131 (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => arithmeticAction M.W (matrixInProof_679 ι t) z ((i, q.1), q.2)) = arithmeticAction M.W t fun j => z (i, j) := by
  funext q
  simp only [arithmeticActionEqSum, matrixInProof_679, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem arithmeticActionMembership {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem injectiveArithmeticAction {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : arithmeticAction W a x = 0) :
    x = 0 := by
  rw [← arithmeticActionEqEval (R := K) x, ← h, ← arithmeticActionIdentity_4, hx, map_zero]

theorem flatEqSub_2 (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((subInProof_116 κ A).rectProd T) = (Sub.pi fun _ : ρ => A).map (matrixInProof_679 ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := iffAndCongrSwap.1 (flatIffElim.1 hy)
    choose z _ hz using fun i =>
      Sub.specIffTop.1 (hT ▸ (flatIffElim.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.submoduleSystemIff.2 fun j => ?_, funext fun p => ?_⟩
    · convert arithmeticActionMembership (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => iffFlatIffSub.1 (hc q.1) q.2
      rw [← arithmeticActionEqEval (R := K) (z _), ← h, ← arithmeticActionIdentity_4, hz]; rfl
    · exact congrFun ((arithmeticActionIdentity_131 t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine flatIffElim.2 (iffAndCongrSwap.2 ⟨fun m => iffFlatIffSub.2 fun k => ?_, fun i => ?_⟩)
    · convert arithmeticActionMembership (t (m, k)) fun j => Sub.submoduleSystemIff.1 hz j using 1
      exact funext fun i => congrFun (arithmeticActionIdentity_131 t z i) (m, k)
    · have : (fun q : μ × κ => arithmeticAction M.W (matrixInProof_679 ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (arithmeticActionIdentity_131 t z i).symm⟩
      exact flatIffElim.1 this

theorem subProductSubmodules_3 (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    rank (M := M) (Sub.pi fun _ : ρ => A) = Fintype.card ρ * rank A := by
  simp [submoduleSystemEqSum]

theorem submoduleSystemIdentity_12 (t : Matrix μ ι K) (h : ∀ x, arithmeticAction M.W t x = 0 → x = 0) (A : M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  have e : Sub.comap t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.subIff_3, Sub.submoduleSystemIffArithmeticAction] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [rank_eq_rank_map_add_rank_inf_ker t A, e, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem flatSingleIdentity (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    rank (M := M) (flat ((subInProof_116 κ A).rectProd T)) = Fintype.card ρ * rank A := by
  rw [flatEqSub_2 h A hT, submoduleSystemIdentity_12 _ (fun z hz => funext fun p => congrFun (injectiveArithmeticAction h _
    ((arithmeticActionIdentity_131 t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), subProductSubmodules_3]

theorem subCard_3 (h : s * t = 1) : rank (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass := by
  rw [submoduleSystemIdentity_12 t (injectiveArithmeticAction h) ⊤, rank_top_eq_card_mul_mass]

def finsuppEqAdd (M : FiniteMassSubmoduleSystem.{0} K) : FiniteMassSubmoduleSystem.{0} K := (M.existsSubalgebraAlgebraicIndependent (Fin 2)).tendstoDistinct (1 / 2) (by norm_num)

theorem flatInProof_5 (A : (M.toSubmoduleSystem.existsSubalgebraAlgebraicIndependent (Fin 2)).Sub ι) : rank (M := finsuppEqAdd M) A = rank (M := M) (flat A) / 2 :=
  (tendstoDistinctENNReal (M.existsSubalgebraAlgebraicIndependent (Fin 2)) (1 / 2) _ A).trans (by rw [flatRel]; push_cast; ring)

def zMod_33 (M : FiniteMassSubmoduleSystem.{0} K) : M.toSubmoduleSystem.Hom (finsuppEqAdd M).toSubmoduleSystem := appToFun M.toSubmoduleSystem (Fin 2)

theorem zModApp (A : M.Sub ι) : rank (M := finsuppEqAdd M) ((zMod_33 M).app ι A) = rank A := by
  refine (flatInProof_5 (M := M) ((zMod_33 M).app ι A)).trans ?_
  show rank (flat (subInProof_116 (Fin 2) A)) / 2 = _
  simp [flatEqSub, subProductSubmodules_3]

theorem indepRange (hM : M.mass = 1) {𝒰 : Set ((finsuppEqAdd M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.DerivationIntermediateFieldCondition (f.compLeft (Fin 2))) :
    Indep (Set.range ((zMod_33 M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := submoduleSystemEqB (zMod_33 M) (𝒱 := Set.univ) (𝒰 := Set.range ((zMod_33 M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := mulEqSubmodule_2 (flat T).1 fun f x hx =>
    GeneratedBy.intermediateFieldAlgebraicNumbers (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [zModApp, flatInProof_5 (M := M) T, flatInProof_5 (M := M) (((zMod_33 M).app ι' A).rectProd T)]
  change rank (flat ((subInProof_116 (Fin 2) A).rectProd T)) / 2 = _
  rw [flatSingleIdentity hst A hT', hT', subCard_3 hst, hM]; ring
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
