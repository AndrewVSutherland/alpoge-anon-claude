module

public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.ToFunInvFun

public import P.PrimeDigitModels.DigitModelConstruction.SubmoduleSystemSub

public import P.PrimeDigitModels.DigitModelConstruction.NonemptyOfIsPushforward

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
export _root_.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel (toLinearMapMembership flatIdentity topInProof)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.WeightedProjectiveModel
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory (OrderDualCondition spanIdentity_40 subgroupEquivEqApp aevalIdentity_72)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (finsuppLapplyIdentity_2 eventuallyGtAtTopMono aevalIdentity_12 finsuppLapplyIdentity zModIdentity_10)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory

open RadialMetricAction

variable {p : ℕ} [Fact p.Prime]

private theorem coneIffTop {M₀ N : FiniteMassSubmoduleSystem (PrimeFieldClosure p)} (φ : M₀.Hom N.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S) {J : Type} {x x' : J → M₀.F}
    (h : L2Filtration.TopComapBoundConstData (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x j)) fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (x' j)) :
    L2Filtration.TopComapBoundConstData x x' := by
  refine ⟨fun j => (FiniteMassSubmoduleSystem.coneIff φ hφ).1 (h.topInProof j), fun i j => ?_⟩
  have o := (FiniteMassSubmoduleSystem.coneIff φ hφ).1 (h.topInProof i)
  obtain ⟨k, k'⟩ := h.comapBound i j
  rw [(h.topInProof i).sEqStep, FiniteMassSubmoduleSystem.matrixIdentity_20, FiniteMassSubmoduleSystem.matrixIdentity_20] at k k'
  exact ⟨(o.sEqStep _).2 k, (o.sEqStep _).2 k'⟩

private theorem allEqIndicatorIdentity {W : ResidueGaussianGeometry p} (D : PrimeDigitModel W) {γ : ℝ → NNReal} (hγ : IsBoundedWeight p γ)
    (n : ℕ) : (D.B DisjointLeftFactTheory.all).F γ (e p n) = D.weightedFiltration γ (coordVar p n) := by
  rw [D.link _ _ _ hγ (by simp [e])]
  congr 1
  funext ω
  simp [linearForm, e, Finsupp.sum_single_index]

theorem xMembership_7 {M M' : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (B' : WeightedProjectiveModel p M')
    {𝒦 : Set (M.F × M'.F)} (spanInProof_19 : SmulBoxClosedConeData 𝒦) (hF : ∀ d, d ≠ 0 → (B.F 1 d, B'.F 1 d) ∈ 𝒦)
    (hH : ∀ φ, IsNonzeroFinitelySupported p φ → (B.H 1 φ, B'.H 1 φ) ∈ 𝒦) {γ} (hγ : IsBoundedWeight p γ) :
    (B.F γ (e p 0), B'.F γ (e p 0)) ∈ 𝒦 ∧ (B.H γ (coordFunctional p 0), B'.H γ (coordFunctional p 0)) ∈ 𝒦 := by
  have key := WeightedProjectiveModel.toLinearMapMembership B B' spanInProof_19 1 0 (fun d hd => hF d fun h0 => hd (by simp [IsSupportedBelow, h0]))
    (fun φ hφ _ => by convert hH φ hφ using 3; rfl) hγ
  refine ⟨by simpa using key.1 (e p 0) (by simp [e]), ?_⟩
  convert key.2 (coordFunctional p 0) (eventuallyGtAtTopMono 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) using 3
  rfl

theorem memComapBoundGe {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) {σ : Type} [Fintype σ] [DecidableEq σ]
    {n : σ → ℕ} (hn : Function.Injective n) :
    L2Filtration.TopComapBoundConstData (fun j : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} => B.F j.2.1 (e p (n j.1)))
      fun j => B.H j.2.1 (coordFunctional p (n j.1)) := by
  obtain ⟨C, -, hmem, edgeInProof_6⟩ := WeightedProjectiveModel.flatIdentity B (fun α => e p (n α)) (fun α => coordFunctional p (n α))
    (fun α => eventuallyGtAtTopMono _) (fun α β => by simp [finsuppLapplyIdentity_2, hn.eq_iff])
  exact ⟨fun j => WeightedProjectiveModel.topInProof B j.2.2 (eventuallyGtAtTopMono _) (by simp [finsuppLapplyIdentity_2]), fun i j =>
    ⟨edgeInProof_6 _ _ i.2.2 _ (hmem _ _ j.2.2).1, edgeInProof_6 _ _ i.2.2 _ (hmem _ _ j.2.2).2⟩⟩

theorem existsExistsInjectiveNatPair (L : Type) [Finite L] : ∃ t : L → ℕ ↪ ℕ, OrderDualCondition t := by
  obtain ⟨k, ⟨f⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨fun l => ⟨fun m => Nat.pair (f l) m, fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩,
    fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨m', h⟩
  exact hab (f.injective (Fin.val_injective (Nat.pair_eq_pair.1 h).1.symm))

theorem OrderDualCondition.injectiveAlgebraMap {L : Type} {t : L → ℕ ↪ ℕ} (h : OrderDualCondition t) :
    Function.Injective fun l => t l 0 := fun a b e =>
  by_contra fun hab => Set.disjoint_left.1 (h hab) ⟨0, rfl⟩ ⟨0, e.symm⟩

variable {W : ResidueGaussianGeometry p} {σ : Type} [Fintype σ] {q : σ → ℕ} (hq : ∀ α, 0 < q α)
  {s : σ → ℕ ↪ ℕ} (hs : OrderDualCondition s) {t : (Σ α, Fin (q α)) → ℕ ↪ ℕ} (ht : OrderDualCondition t)

include hq hs ht

theorem existsSub_7 : ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
    ∀ α (y : (ℕ ↪ ℕ) → W.M.F), (∀ᶠ i in atTop, FilterLocalRangeImageAllEventually i y) → ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = y (s α) ∧
      FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩) := by
  let R : Set (W.M.F × W.M.F) := {z | ∀ᶠ i in Filter.atTop, z = (0, 0) ∨
    ∃ (α : σ) (y : (ℕ ↪ ℕ) → W.M.F), DisjointLeftFactTheory.FilterLocalRangeImageAllEventually i y ∧
      z = (y (s α), (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l => y (t ⟨α, l⟩))}
  obtain ⟨M₀, φ, ψ, hφ, hψ, hR⟩ := DisjointLeftFactTheory.existsSub_2 R
    (Filter.Eventually.of_forall fun _ => Or.inl rfl) fun {ρ κ} _ _ v z a hz => by
    obtain ⟨i, hi⟩ := (Filter.eventually_all.2 fun k => hz k).exists
    refine DisjointLeftFactTheory.equivFinCardGt (I := fun α => coordIndices p (s α) i)
      (fun α β h => DisjointLeftFactTheory.disjointInProof (hs h)) hq
      (g := fun α k => DisjointLeftFactTheory.supportEqAlgebraMap ((DisjointLeftFactTheory.SupportMonomialCondition.nonempty_of_isPushforward i (s α) (t ⟨α, k⟩)).some.existsCastSubmatrix p))
      (I' := fun α k => coordIndices p (t ⟨α, k⟩) i) (fun α k => DisjointLeftFactTheory.SupportMonomialCondition.move _)
      (fun a b h => DisjointLeftFactTheory.disjointInProof (ht h))
      v z a fun k => ?_
    rcases hi k with h0 | ⟨α, y, hy, hk⟩
    · exact Or.inl h0
    obtain ⟨x, hx, hxy⟩ := DisjointLeftFactTheory.FilterLocalRangeImageAllEventually.rangeImageIdentity_2 hy (s α)
    refine Or.inr ⟨α, x, hx, ?_⟩
    rw [hk, hxy]
    congr 2
    exact congrArg (boxSum Finset.univ) (funext fun l => (hy.carry _ _ _).symm)
  exact ⟨M₀, φ, ψ, hφ, hψ, fun α y hy => hR _ (hy.mono fun i hi => Or.inr ⟨α, y, hi, rfl⟩)⟩

theorem existsSub_3 [DecidableEq σ] (D : PrimeDigitModel W) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)) (φ ψ : M₀.toSubmoduleSystem.Hom W.M.toSubmoduleSystem)
    (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := W.M) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
    (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedWeight p γ} → M₀.F), L2Filtration.TopComapBoundConstData x x' ∧ ∀ α γ,
      FiniteMassSubmoduleSystem.mapFiltration φ hφ (x (α, γ)) = D.weightedFiltration γ.1 (coordVar p (s α 0)) ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ (x (α, γ)) =
        (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun l =>
          D.weightedFiltration (γ.1 ∘ aevalIdentity_12 p √(q α)) (coordVar p (t ⟨α, l⟩ 0)) := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, hpowImpl⟩ := existsSub_7 (W := W) hq hs ht
  set B := D.B DisjointLeftFactTheory.all
  have key : ∀ j : σ × {γ // IsBoundedWeight p γ}, ∃ z : M₀.F × M₀.F,
      FiniteMassSubmoduleSystem.mapFiltration φ hφ z.1 = B.F j.2 (e p (s j.1 0)) ∧
      FiniteMassSubmoduleSystem.mapFiltration ψ hψ z.1 = (NNReal.sqrt (q j.1))⁻¹ •
        boxSum Finset.univ (fun l => D.weightedFiltration (j.2 ∘ aevalIdentity_12 p √(q j.1)) (coordVar p (t ⟨j.1, l⟩ 0))) ∧
      FiniteMassSubmoduleSystem.mapFiltration φ hφ z.2 = B.H j.2 (coordFunctional p (s j.1 0)) := by
    rintro ⟨α, γ, hγ⟩
    obtain ⟨B₁, hB₁⟩ := DisjointLeftFactTheory.subgroupEquivEqApp B (s α)
    have : Nonempty (Fin (q α)) := ⟨⟨0, hq α⟩⟩
    obtain ⟨B₂, hB₂⟩ := DisjointLeftFactTheory.spanIdentity_40 B (t := fun l : Fin (q α) => t ⟨α, l⟩)
      (fun a b hab => ht (by simpa using hab)) (NNReal.sqrt_pos.2 (Nat.cast_pos.2 (hq α)))
    have hcast : ((NNReal.sqrt (q α) : NNReal) : ℝ) = √(q α : ℝ) := by simp
    obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩⟩ := xMembership_7 B₁ B₂ (DisjointLeftFactTheory.rangeGt_3 φ ψ hφ hψ)
      (fun d hd => by
        rw [(hB₁ 1 (IsBoundedWeight.const 1)).1 d, (hB₂ 1 (IsBoundedWeight.const 1)).1 d hd]
        exact (hpowImpl α _ (DisjointLeftFactTheory.allGt_2 D hd)).imp fun x h => Prod.ext h.1 h.2)
      (fun φ' hφ' => by
        rw [(hB₁ 1 (IsBoundedWeight.const 1)).2 φ', (hB₂ 1 (IsBoundedWeight.const 1)).2 φ' hφ']
        exact (hpowImpl α _ (DisjointLeftFactTheory.allGt D hφ')).imp fun x h => Prod.ext h.1 h.2) hγ
    simp only [Prod.mk.injEq] at hx hx'
    refine ⟨(x, x'), by rw [hx.1, (hB₁ γ hγ).1, zModIdentity_10], ?_, by rw [hx'.1, (hB₁ γ hγ).2, finsuppLapplyIdentity]⟩
    rw [hx.2, (hB₂ γ hγ).1 _ (by simp [e])]
    congr 2
    funext l
    rw [zModIdentity_10, ← hcast, allEqIndicatorIdentity D (hcast ▸ aevalIdentity_72 hγ (by simpa using hq α))]
  choose z hz using key
  refine ⟨M₀, φ, ψ, hφ, hψ, fun j => (z j).1, fun j => (z j).2, coneIffTop φ hφ ?_,
    fun α γ => ⟨(hz (α, γ)).1.trans (allEqIndicatorIdentity D γ.2 _), (hz (α, γ)).2.1⟩⟩
  rw [show (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z j).1) = _ from funext fun j => (hz j).1,
    show (fun j => FiniteMassSubmoduleSystem.mapFiltration φ hφ (z j).2) = _ from funext fun j => (hz j).2.2]
  exact memComapBoundGe B (n := fun α => s α 0) (DisjointLeftFactTheory.OrderDualCondition.injectiveAlgebraMap hs)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
