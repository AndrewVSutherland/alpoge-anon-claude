module
public import P.Framework.SubmoduleSystems.L2Filtrations.StepIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.IntSubTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def SupportMonomialCondition (p : M.W →ₗ[K] M.W) (c c' : TopIntSmulSubData M) : Prop :=
  (∀ m, ∀ w ∈ (mulEqDiagonal c.z m).analyticAtIdentity, p w ∈ (mulEqDiagonal c'.z m).analyticAtIdentity) ∧ ∀ m, ∀ w ∈ (mulEqDiagonal c.z' m).analyticAtIdentity, p w ∈ (mulEqDiagonal c'.z' m).analyticAtIdentity

theorem SupportMonomialCondition.swap {p : M.W →ₗ[K] M.W} {c c' : TopIntSmulSubData M} (h : SupportMonomialCondition p c c') : SupportMonomialCondition p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem subBound_54 {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank (U ⊓ X) ≤ FiniteMassSubmoduleSystem.rank Y - FiniteMassSubmoduleSystem.rank (X ⊓ Y) := by
  have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf U X; have := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf X Y
  have := FiniteMassSubmoduleSystem.strictMono_rank.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem subBound_59 {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    FiniteMassSubmoduleSystem.rank (J ⊓ X) - FiniteMassSubmoduleSystem.rank (J ⊓ Y) ≤ FiniteMassSubmoduleSystem.rank X - FiniteMassSubmoduleSystem.rank Y := by
  have := subBound_54 (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.analyticAtIdentity ↔ p w = 0) (sumMemSubmodule_2 : ∀ w, w - p w ∈ B.analyticAtIdentity)
  {c c' : TopIntSmulSubData M} (h : SupportMonomialCondition p c c') (h' : SupportMonomialCondition p c' c')

include h in
private theorem wIdentityConvRhsEq (m : ℤ) (w : M.W) : p (degreeOfEqMinpoly c m w) = degreeOfEqMinpoly c' m (p w) := by
  have hc : ∀ l, degreeOfEqMinpoly c' l (p (degreeOfEqMinpoly c l w)) = p (degreeOfEqMinpoly c l w) := fun l =>
    wIdentity_6 (h.1 l _ (stepMembershipMem c l w)) (h.2 (-l) _ (stepIdentityCastNegMem c l w))
  conv_rhs => rw [← iccEqW c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, valueEqZero_144 c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [valueEqZero_175, valueEqZero_281, hm]

include ker sumMemSubmodule_2 h h' in
private theorem iSupLeSubAddCancelLe {V : M.Sub Unit} (hV : B ≤ V) : c.subInProof_27 Unit V ≤ c'.subInProof_27 Unit V := by
  have hB : B ≤ c'.subInProof_27 Unit V := uLeV fun b hb => by
    rw [← iccEqW c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have hmBImpl : degreeOfEqMinpoly c' m b ∈ B.analyticAtIdentity := (ker _).2 (by rw [wIdentityConvRhsEq h', (ker b).1 hb, map_zero])
    simpa only [linearMapCongrFunEq_2] using addIdentityLeISupMem (hALe hV hmBImpl) (stepMembershipMem c' m b)
  have pV : ∀ a ∈ V.analyticAtIdentity, p a ∈ V.analyticAtIdentity := fun a ha => by simpa using sub_mem ha (hALe hV (sumMemSubmodule_2 a))
  rw [addIdentity_96 c V]
  refine iSup_le fun m => uLeV fun w hw => ?_
  obtain ⟨hw1, hw2Impl⟩ := iffIffAddIff.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := addIff_6.1 hw1
  obtain ⟨haVImpl, ham⟩ := iffIffAddIff.1 ha
  have hwmImpl : a + b ∈ (mulEqDiagonal c.z m).analyticAtIdentity := add_mem ham (hALe (antitoneInProof_2 c.z (by omega)) hb)
  have e : a + b = degreeOfEqMinpoly c m a := by
    rw [← wIdentity_6 hwmImpl hw2Impl, map_add, (iffSubIccIff.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (degreeOfEqMinpoly c m a) (p (degreeOfEqMinpoly c m a))]
  refine add_mem (hALe hB (sumMemSubmodule_2 _)) ?_
  rw [wIdentityConvRhsEq h]
  exact addIdentityLeISupMem (pV a haVImpl) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem leadBound_3 {E : M.Sub (Fin n)} (hE : E ≤ subInProof (mulEqDiagonal c.z) n N) (hEImpl : E ≤ subInProof (mulEqDiagonal c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := uLeV fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (leadIff hE).1 hw
  refine subIff_16.2 ⟨supportMonomial_16 c' n N x, (leadIff hEImpl).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [supportMonomial_16, supportMonomial_16, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, wIdentityConvRhsEq h, wIdentityConvRhsEq h', sub_self])

include sumMemSubmodule_2 h in
private theorem iteratedPreimage_5 (m : ℤ) :
    FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z m) - FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z (m + 1)) ≤
      FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z m ⊓ B) - FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z (m + 1) ⊓ B) := by
  have hs : mulEqDiagonal c'.z (m + 1) ≤ mulEqDiagonal c'.z m := antitoneInProof_2 c'.z (by omega)
  have := subBound_54 (U := mulEqDiagonal c.z (m + 1) ⊓ mulEqDiagonal c'.z m) (X := mulEqDiagonal c'.z (m + 1)) (Y := mulEqDiagonal c'.z m ⊓ B)
    (uLeV fun w hw => subIff_16.2 ⟨p w, h.1 (m + 1) w (iffIffAddIff.1 hw).1,
      iffIffAddIff.2 ⟨sub_mem (iffIffAddIff.1 hw).2
        (hALe hs (h.1 (m + 1) w (iffIffAddIff.1 hw).1)), sumMemSubmodule_2 w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include sumMemSubmodule_2 h in
private theorem supportMonomial_37 : FiniteMassSubmoduleSystem.rank (M := M) (subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) n N ⊓ subInProof (mulEqDiagonal c.z) n (N + 1)) -
    FiniteMassSubmoduleSystem.rank (subInProof (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) n (N + 1)) ≤ FiniteMassSubmoduleSystem.rank B := by
  let f : ℕ → ℝ := fun i => FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (N - i) ⊓ mulEqDiagonal c'.z (N - i) ⊓ mulEqDiagonal c.z (N + 1 - i)) -
      FiniteMassSubmoduleSystem.rank (M := M) (mulEqDiagonal c.z (N + 1 - i) ⊓ mulEqDiagonal c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (mulEqDiagonal c'.z _),
      inf_eq_right.2 (antitoneInProof_2 c.z (by omega : N - i ≤ N - i + 1))]
    linarith [iteratedPreimage_5 sumMemSubmodule_2 h (N - i)]
  simp only [subInProof, submoduleSystemSubGt, sumIdentity_7, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ FiniteMassSubmoduleSystem.rank B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (FiniteMassSubmoduleSystem.strictMono_rank.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M)

include hg sumMemSubmodule_2 h in
private theorem leadBound_2 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.rank - FiniteMassSubmoduleSystem.rank (lead c (n + 1) N (freeAlgebraLePow 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) g (n + 1) N)) ≤ FiniteMassSubmoduleSystem.rank B := by
  have hΓ : Antitone fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m := fun a b hab =>
    inf_le_inf (antitoneInProof_2 _ hab) (antitoneInProof_2 _ hab)
  have hS : freeAlgebraLePow 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) g (n + 1) N ≤ subInProof (mulEqDiagonal c.z) (n + 1) N :=
    (infLeRightLe 𝔟 _).trans (supportMonomialLe fun _ => inf_le_left)
  have e := addIdentity_153 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) hg (n := n) (N := N)
    (by simp only [botIdentity_6 c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [topIdentity_8 c.int h₁, topIdentity_8 c'.int h₁', inf_top_eq])
  have := subBound_59 (𝔟.supportMemIdeal g (n + 1))
    (le_inf (addBound_64 hΓ (n + 1) N) (supportMonomialLe (s' := mulEqDiagonal c.z) fun _ => inf_le_left))
  have := supportMonomial_37 sumMemSubmodule_2 h (n := n + 1) (N := N)
  rw [leadEqSub hS]
  simp only [freeAlgebraLePow, inf_assoc] at e this ⊢
  linarith

include hg ker sumMemSubmodule_2 h h' in
private theorem relLeMul : RealValuedLattice.rel (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c') ≤ 2 * FiniteMassSubmoduleSystem.rank B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := leadBound_2 sumMemSubmodule_2 h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← addIdentityBotIdentityEq 𝔟 hg c] at hlg
  set E := freeAlgebraLePow 𝔟 (fun m => mulEqDiagonal c.z m ⊓ mulEqDiagonal c'.z m) g (2 * R + 1) R
  have hE : E ≤ subInProof (mulEqDiagonal c.z) (2 * R + 1) R :=
    (infLeRightLe 𝔟 _).trans (supportMonomialLe fun _ => inf_le_left)
  have hEImpl : E ≤ subInProof (mulEqDiagonal c'.z) (2 * R + 1) R :=
    (infLeRightLe 𝔟 _).trans (supportMonomialLe fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ detLogIff 𝔟 g c := by
    rw [← leadIdentity_2 (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact leadBound (inf_le_inf_left _ (supportMonomialLe fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ detLogIff 𝔟 g c' := by
    rw [← leadIdentity_2 (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact leadBound (inf_le_inf_left _ (supportMonomialLe fun _ => inf_le_right))
  replace hG' := (leadBound_3 ker h h' hE hEImpl).trans (sup_le_sup_right hG' B)
  rw [swapIdentity, swapIdentity]
  have hY := ((swap c).monotoneInProof_13 Unit hG').trans
    (iSupLeSubAddCancelLe ker sumMemSubmodule_2 h.swap h'.swap le_sup_right)
  have h1 := subBound_59 ((swap c).subInProof_27 Unit (detLogIff 𝔟 g c)) ((swap c').monotoneInProof_13 Unit
    (le_sup_left : detLogIff 𝔟 g c' ≤ detLogIff 𝔟 g c' ⊔ B))
  have h2 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf ((swap c).monotoneInProof_13 Unit hG) hY)
  have h3 := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (detLogIff 𝔟 g c') B
  have h4 : 0 ≤ FiniteMassSubmoduleSystem.rank (detLogIff 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [TopIntSmulSubData.topIntMatrixEq] at h1 h2
  rw [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, TopIntSmulSubData.topIntMatrixEq]
  linarith

end Projection

theorem stepLeMul {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c c' : TopIntSmulSubData M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    RealValuedLattice.rankDistance (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c') ≤ 4 * FiniteMassSubmoduleSystem.rank B := by
  obtain ⟨p, hCoeffMemComap, ker, sumMemSubmodule_2⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.analyticAtIdentity, p a = a) ∧
      (∀ w, w ∈ B.analyticAtIdentity ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.analyticAtIdentity := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => iffIffSub_3.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.analyticAtIdentity, p w ∈ S'.analyticAtIdentity := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := addIff_6.1 hw
    rw [map_add, (ker b).1 (iffIffAddIff.1 hb).2, add_zero, hCoeffMemComap a (iffIffAddIff.1 ha).2]
    exact hALe hS' ha
  have h1 := relLeMul ker sumMemSubmodule_2
    ⟨fun m => key m _ (by simp [mulEqDiagonal]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [mulEqDiagonal]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [mulEqDiagonal]) _ inf_le_left,
      fun m => key m _ (by simp [mulEqDiagonal]) _ inf_le_left⟩ hg 𝔟
  have h2 := relLeMul ker sumMemSubmodule_2
    ⟨fun m => key m _ (by simp [mulEqDiagonal]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [mulEqDiagonal]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [mulEqDiagonal]) _ inf_le_left,
      fun m => key m _ (by simp [mulEqDiagonal]) _ inf_le_left⟩ hg 𝔟
  have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c')
  rw [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq] at h1 h2
  rw [inf_comm] at h2
  rw [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq]
  linarith

end BinaryForms.IntSubTheory
end ArithmeticProofFramework
