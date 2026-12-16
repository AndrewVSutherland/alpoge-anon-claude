module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AdjoinIdentity2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {D S C R : Type}

private theorem tendstoInProof_8 {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ}
    {g : D → ℝ} {a : ℝ} (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m)))
    (hg : Tendsto g 𝒟 (𝓝 a)) : Tendsto f (isHomogeneousEqMatrix 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U ⟨ha, hU⟩ => filterIff_3.2 ?_
  filter_upwards [h, hg (hU.mem_nhds ha)] with m hm hgm
  exact hm (hU.mem_nhds hgm)

def injectiveEqAlgebraMap {𝒜 : S → Type} (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (c : C) (z : ℕ × S) : mvPolynomialMatrix (𝒜 z.2) :=
  (u c z.2).evalIff (1 / (z.1 + 1))

def IdealMembershipCondition (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).idealMembership ≤ B

def IocEvalIffCondition (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)) (t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱,
    (evalEqZero 1 ((t k σ).evalIff η) ((u c σ).evalIff η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.IsPositivelyHomogeneous) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {t : R → ∀ σ, mvPolynomialMatrix (𝒜 σ)}

private theorem tendstoGtLam_20 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) elimDistinct (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left
    (Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite)

theorem IdealMembershipCondition.arithmeticEffectiveForm_3 (h : IdealMembershipCondition (𝒱 : Filter S) u) :
    TendstoIdealMembershipCondition (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) (injectiveEqAlgebraMap u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have h0 : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1)) (isHomogeneousEqMatrix elimDistinct 𝒱) (𝓝 0) :=
    tendstoInProof_8 (.of_forall fun _ => tendsto_const_nhds) tendstoGtLam_20
  refine squeeze_zero' (.of_forall fun z => mvPolynomialMatrix.valueNonneg_30 _) ?_ (by simpa using h0.const_mul B)
  refine filterIff_3.2 (.of_forall fun m => hB.mono fun σ hσ => ?_)
  show ((u c σ).evalIff (1 / ((m : ℝ) + 1))).idealMembership ≤ B * ((m : ℝ) + 1)⁻¹
  rw [mvPolynomialMatrix.evalIffEqMul_3 _ (by positivity), one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right hσ (by positivity)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem IdealMembershipCondition.iocLeB (h : IdealMembershipCondition (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).idealMembership ≤ B := by
  choose B hB using fun i => h (c i)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  exact ⟨M, eventually_all.2 fun i => (hB i).mono fun σ hσ => hσ.trans (hM i)⟩

private theorem IocEvalIffCondition.iocLeB (h : IocEvalIffCondition F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι]
    [Fintype κ] (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S),
      ∀ k i, (evalEqZero 1 ((t (r k) σ).evalIff η) ((u (c i) σ).evalIff η)).ex F 1 ≤ B := by
  choose B hB using fun p : κ × ι => h (c p.2) (r p.1)
  obtain ⟨M, hM⟩ := Finite.exists_le B
  refine ⟨M, fun η hη => ?_⟩
  filter_upwards [eventually_all.2 fun p => hB p η hη] with σ hσ k i
  exact (hσ (k, i)).trans (hM (k, i))

section EtaleCoordinatesFrameCurParData
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
  (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (SlopeMonoAdjacentGeomMeanLeArithTheory.evalIff_7 (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ)
    (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem iocLeB_2 (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨carrierInProof_21, aevalInProof_82⟩ := hu.iocLeB fun i => (a i).c
  obtain ⟨SubmoduleMatrixCondition, hValuationEqBy⟩ := ht.iocLeB fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.iocLeB (fun i => (a i).c) fun k => (b k).c
  have hR := le_max_right 0 (max carrierInProof_21 SubmoduleMatrixCondition)
  exact ⟨_, fun η hη => (aevalInProof_82.and (hValuationEqBy.and (hB η hη))).mono fun σ h =>
    SlopeMonoAdjacentGeomMeanLeArithTheory.evalIffLeExp F _ _ _ _ m hη (le_max_left _ _)
      (fun k => (h.2.1 k).trans ((le_max_right _ _).trans hR))
      (fun i => (h.1 i).trans ((le_max_left _ _).trans hR)) h.2.2⟩

private theorem iocMembership (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧
        Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := iocLeB_2 b a m hu ht hb
  have h0 : ∀ η σ, 0 ≤ val F u t b a m η σ := fun _ _ => kroneckerMapTraceEnd.valueNonneg_16 _ _ _
  have hG : ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (val F u t b a m η) 𝒱 (𝓝 (ultralimit 𝒱 (val F u t b a m η))) := fun η hη =>
    tendstoTendstoGt 𝒱 ((hB η hη).mono fun σ h => abs_le.2 ⟨by linarith [h0 η σ], h⟩)
  have hc : ConvexOn ℝ (Set.Ioc 0 1) fun η => ultralimit 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p q hp hq hpq => ?_⟩
    obtain rfl : p = 1 - q := by linarith
    simp only [smul_eq_mul]
    refine le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hq hpq))
      (((hG x hx).const_mul _).add ((hG y hy).const_mul _)) fun σ => ?_
    exact SlopeMonoAdjacentGeomMeanLeArithTheory.evalIffBound F _ _ _ _ m x y ⟨hq, by linarith⟩
  obtain ⟨L, hL⟩ := SlopeMonoAdjacentGeomMeanLeArithTheory.tendstoGt_21 hc fun η hη =>
    ⟨ge_of_tendsto (hG η hη) (.of_forall (h0 η)), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem tendstoGt_38 (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (adjoinIdentity s (fun k => (injectiveEqAlgebraMap t (b k).c z).up (-(s * (b k).h)))
        (fun i => (injectiveEqAlgebraMap u (a i).c z).up (s * (a i).h)) m).ex F s) (isHomogeneousEqMatrix elimDistinct 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := iocMembership b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) elimDistinct (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using tendstoGtLam_20.div_const s, .of_forall fun n => div_pos (by positivity) hs⟩
  refine tendstoInProof_8 ?_ (hL.comp hη)
  filter_upwards [hη.eventually (Ioc_mem_nhdsGT one_pos)] with n hn
  refine (hG _ hn).congr fun σ => ?_
  exact (SlopeMonoAdjacentGeomMeanLeArithTheory.adjoinIdentityEqEvalIff F (fun k => t (b k).c σ) (fun k => (b k).h)
    (fun i => u (a i).c σ) (fun i => (a i).h) m hF hs (1 / (n + 1))).symm

end EtaleCoordinatesFrameCurParData

include hF in
theorem existsElimDistinctFilter (hu : IdealMembershipCondition (𝒱 : Filter S) u) (ht : IdealMembershipCondition (𝒱 : Filter S) t)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u t) : ∃ r : CardMonoCondition C R, r.LocSubmoduleCondition_2 ∧ ∀ s > (0 : ℝ),
      TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) s (injectiveEqAlgebraMap u) (injectiveEqAlgebraMap t)
        r := by
  obtain ⟨r, hr, hsh⟩ := existsDataAtToNNReal F (isHomogeneousEqMatrix elimDistinct 𝒱) one_pos (injectiveEqAlgebraMap u) (injectiveEqAlgebraMap t) hu.arithmeticEffectiveForm_3
    ht.arithmeticEffectiveForm_3 fun c k => (hb c k).imp fun B hB => filterIff_3.2 (.of_forall fun n =>
      hB (1 / (n + 1)) ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩)
  refine ⟨r, hsh, fun s hs => ?_⟩
  intro ι κ _ _ b a m
  obtain ⟨L, hL⟩ := tendstoGt_38 hF b a m hu ht hb
  rw [← tendsto_nhds_unique (hL 1 one_pos) (hr b a m)]
  exact hL s hs

end ArithmeticProofFramework.FlatRealization
