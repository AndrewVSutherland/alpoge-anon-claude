import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import P.MilnorWoodMethod.TowerVolumeBounds.ConnectedComponentInIdentity
import P.MilnorWoodMethod.TowerVolumeBounds.IntegralIdentityIdentity
import P.MilnorWoodMethod.TowerVolumeBounds.DimEqCard

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.Core
open PathConnectedSpaceConnectedTheory SInfSmulOfNonnegLimsupEqTheory ZeroXCoeToEquivTheory

theorem algebraicClosureIdealMap : ModelConditionCondition_9 := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have hproj : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have hPolynomialIdentityIdentity_18 : ∀ j (h : i ≤ j) g y, A.polynomialIdentity_2 h (e j g y) = e i g (A.polynomialIdentity_2 h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have hIsCoveringMapIdentity : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.GenElimCondition i := Quotient.mk'' a with algebraMapInProof_189
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have hEncardEqIndex : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have hVolumeNeTop : F.Finite := Set.finite_of_encard_eq_coe hEncardEqIndex
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (hVolumeNeTop.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [algebraMapInProof_189, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have hToSubringIdentity : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, hproj]
  have himgImpl : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [connectedComponentInIdentity S _ (hToSubringIdentity k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [hproj]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have hclImpl : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    isClopenConnectedComponentIn hU.1 hIsCoveringMapIdentity z
  have hConnectedComponentInMembership : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' hyyImpl
    have h1 : e i (g k) y ∈ k.1 := himgImpl k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [hyyImpl, ← himgImpl k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have hConnectedComponentInIdentity : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := connectedComponentInIdentity_2 hU hIsCoveringMapIdentity hw hz
    have nonnegativeGt : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ nonnegativeGt⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ nonnegativeGt⟩) '' connectedComponentIn S z := by
      rw [himgImpl]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le hVolumeNeTop
      _ = (A.N i).index := by rw [Set.ncard_def, hEncardEqIndex]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, SpaceMvPolynomialIsCoveringMapOnData.α, hpI, hproj]
    have hvImpl := integralIdentityIdentity_35 (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (dimEqCard_2 (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI hToSubringIdentity h0 hclImpl hConnectedComponentInMembership hConnectedComponentInIdentity _ (hinv s ε)).2
    exact hvImpl.symm.le
  · have hcomp : A.proj i ∘ A.polynomialIdentity_2 h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have hstepc : Continuous (A.polynomialIdentity_2 h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.polynomialIdentity_2 h) =
        SpaceMvPolynomialIsCoveringMapOnData.mk (A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show SpaceMvPolynomialIsCoveringMapOnData.mk _ ((U.p ∘ A.proj i) ∘ A.polynomialIdentity_2 h) U.Δ = SpaceMvPolynomialIsCoveringMapOnData.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have hPolynomialMemJ : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [hproj]
    have hPullIff : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [hproj]
    have hPolynomialIdentityEqBy_7 : A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have hIsClopenIdentity : IsClopen ((↑) ⁻¹' (A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have hmemJ : ∀ y : (U.pull (A.proj j)).Ω, A.polynomialIdentity_2 h y.1 ∈ S := fun y => by
        show A.proj i (A.polynomialIdentity_2 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      hclImpl.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.polynomialIdentity_2 h y, hmemJ y⟩ : S))
        (Continuous.subtype_mk (hstepc.comp continuous_subtype_val) hmemJ)
    have hYMemPolynomialIdentity : ∀ (k k' : 𝒞) y y', y ∈ A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z →
        y' ∈ A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' hyyImpl
      refine hConnectedComponentInMembership k k' _ _ hy hy' ?_
      rw [← hPolynomialIdentityIdentity_18, ← hPolynomialIdentityIdentity_18, hyyImpl]
    have hPolynomialIdentityMembership : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.polynomialIdentity_2 h y ∈ S := by
        show A.proj i (A.polynomialIdentity_2 h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := hConnectedComponentInIdentity _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.polynomialIdentity_2 h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← hPolynomialIdentityIdentity_18, Homeomorph.apply_symm_apply, hk]
      show A.polynomialIdentity_2 h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (dimEqCard_2 (U.pull (A.proj j)) (A.polynomialIdentity_2 h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) hPolynomialMemJ hPullIff hPolynomialIdentityEqBy_7 hIsClopenIdentity hYMemPolynomialIdentity hPolynomialIdentityMembership (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, hproj]).1
    rw [hreg, this]
    exact le_rfl

end Arithmetic.MilnorWood.Core
