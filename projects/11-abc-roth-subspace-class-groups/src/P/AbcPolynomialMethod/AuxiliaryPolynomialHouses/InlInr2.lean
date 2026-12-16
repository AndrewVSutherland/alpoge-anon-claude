import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.ZeroLeOne
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open _root_.NumberField MvPolynomial OneLeExpHouseTheory

section Field
variable {F : Type} [Field F] [NumberField F]

def invFunNum_2 {d q : ℕ} (num : InfinitePlace F → Fin d) (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (ρ :
    Fin d) : Fin q :=
  infinitePlaceInProof_42 (Function.invFun num ρ)

open Classical in
def rangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ :
    Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem numIdentity_3 {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective
    num)
    (infinitePlaceInProof_42 : InfinitePlace F → Fin q) (w : InfinitePlace F) : invFunNum_2 num infinitePlaceInProof_42 (num w) = infinitePlaceInProof_42 w := by
  unfold invFunNum_2
  rw [Function.leftInverse_invFun hnum w]

theorem rangeNumIdentity {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : rangeNum num c (num
        w) i = c w i := by
  unfold rangeNum
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem rangeNumEqZero {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F →
    Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : rangeNum num c ρ i = 0 := by
  unfold rangeNum
  rw [if_neg hρ]

theorem mulLeRangeNum {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N →
    ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hc2Impl : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ rangeNum num c ρ i ∧ rangeNum num c ρ i ≤ 1 := by
  unfold rangeNum
  split_ifs
  · exact ⟨hc2Impl _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def inlInr_68 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (finiteIndexInProof_15 : Fin d → Fin
    q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (mvPolynomialEqDet : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (y' : InrCarrier_2 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : InrCarrier_2 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : InrCarrierCarrier N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (finiteIndexInProof_15 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => mvPolynomialEqDet g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, mvPolynomialEqDet g ^ arithmeticRoth_7 N q t g,
      a, cc, gg, s₀, t₀] k

omit [NumberField F] in
theorem evalEqSubgroup_2 {N q d r₁ : ℕ} (z : InrCarrierCarrier N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvPolynomialInProof_134 (𝓞 F) j) = subgroupInProof_22 (fun b i => z (InrCarrierCarrier.y b i)) j := by
  unfold mvPolynomialInProof_134 subgroupInProof_22
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

end Field
end ExplicitBounds.SubspaceTheorem
