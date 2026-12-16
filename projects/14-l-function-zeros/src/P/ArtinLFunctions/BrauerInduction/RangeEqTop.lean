module

public import P.ArtinLFunctions.BrauerInduction.SubgroupEqSum
public import P.ArtinLFunctions.BrauerInduction.PrimeMembership
public import P.ArtinLFunctions.BrauerInduction.MIdentity
public import P.ArtinLFunctions.BrauerInduction.ExistsSubgroup
public import P.ArtinLFunctions.BrauerInduction.IndexSubgroup

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module

namespace SubgroupOfEquivOfLeSubgroupOfTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def mIdentity_38 (H : Subgroup G) (g : G) : ℤ :=
  ((mIdentity_19 H g).choose : ℤ)

theorem mIdentityIdentity (H : Subgroup G) (g : G) : ((mIdentity_38 H g : ℤ) : ℂ) = artinLSeries_3 H 1 g := by
  rw [mIdentity_38, Int.cast_natCast]
  exact (mIdentity_19 H g).choose_spec.symm

def rangeEqTop (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, SubgroupPrimeCondition_2 H ∧ f = mIdentity_38 H}

theorem indexSubgroupSubgroupOf {H L : Subgroup G} (hH : SubgroupPrimeCondition_2 H) (hL : L ≤ H) :
    SubgroupPrimeCondition_2 L :=
  SubgroupPrimeCondition_2.indexSubgroup (hH.projectiveVarietiesIdentity (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem mIdentityMemAddSubgroup {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, SubgroupPrimeCondition_2 (L i)) : (∑ i, mIdentity_38 (L i)) ∈ AddSubgroup.closure (rangeEqTop G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem genEqOrder_2 {a b : G → ℤ} (ha : a ∈ rangeEqTop G) (hb : b ∈ rangeEqTop G) :
    a * b ∈ AddSubgroup.closure (rangeEqTop G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, logDiscr_22, hprodImpl⟩ := subgroupEqSum_2 H K
  have key : mIdentity_38 H * mIdentity_38 K = ∑ i, mIdentity_38 (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, mIdentityIdentity]
    exact hprodImpl g
  rw [key]
  exact mIdentityMemAddSubgroup L fun i => indexSubgroupSubgroupOf hH (logDiscr_22 i)

theorem mulMemAddSubgroup_2 {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (rangeEqTop G))
    (hb : b ∈ AddSubgroup.closure (rangeEqTop G)) : a * b ∈ AddSubgroup.closure (rangeEqTop G) := by
  have hgen : ∀ x ∈ rangeEqTop G, ∀ y ∈ AddSubgroup.closure (rangeEqTop G),
      x * y ∈ AddSubgroup.closure (rangeEqTop G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact genEqOrder_2 hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem addSubgroupMembership_32 : (1 : G → ℤ) ∈ AddSubgroup.closure (rangeEqTop G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    primeMembership (AddSubgroup.closure (rangeEqTop G)) (fun a ha b hb => mulMemAddSubgroup_2 ha hb) h1
  obtain ⟨H, m, hH, hm, hpmImpl⟩ := existsSubgroup_6 x p hp
  have hmem : mIdentity_38 H ∈ AddSubgroup.closure (rangeEqTop G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have hvalImpl : mIdentity_38 H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [mIdentityIdentity, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [hvalImpl] at hpx
  exact hpmImpl (Int.natCast_dvd_natCast.mp hpx)

theorem sumIdentity_270 {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (rangeEqTop G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, SubgroupPrimeCondition_2 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * artinLSeries_3 (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [mIdentityIdentity]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end SubgroupOfEquivOfLeSubgroupOfTheory

theorem sumEqOne_5 (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, SubgroupPrimeCondition_2 (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * artinLSeries_3 (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    SubgroupOfEquivOfLeSubgroupOfTheory.sumIdentity_270 (SubgroupOfEquivOfLeSubgroupOfTheory.addSubgroupMembership_32 (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end ArtinLSeries
