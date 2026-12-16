module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
public import P.ResidueConePoints.CoordinateUpdates.ConeRange
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.CoordinateUpdates.PowLeDist
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

namespace Hi'iSmulMulTheory

theorem submoduleZModIdentity_28 {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → MixedSampleSpace → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (hJDistinct_2 : i' ≠ j) (hNeInProof_10 : j' ≠ i) (s χ : ZMod m) :
    submoduleZMod_3 (submoduleZMod_3 E i' j' χ) i j s = submoduleZMod_3 (submoduleZMod_3 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [submoduleZMod_3, Function.update_of_ne hi'i.symm, Function.update_of_ne hJDistinct_2.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [submoduleZMod_3, Function.update_of_ne hi'i, Function.update_of_ne hNeInProof_10]
    · simp [submoduleZMod_3, Function.update_of_ne hα, Function.update_of_ne hα']

theorem submoduleZModIdentity_21 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, MeasurableCondition n (b i)) {i j : ι} (hij : i ≠ j) (hbbImpl : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hF : IsUniformLocal fun o α => F α o) :
    w.lNeCard P n b (submoduleZMod_3 F i j χ) = w.lNeCard P n b F := by
  have key := ZeroFreeHalfPlane.PairMemDomUpperData.updateIdentity w P h7 hb hij 0 (fun m μ _ => by simp [hbbImpl]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [submoduleZMod_3]
  · simp [submoduleZMod_3, Function.update_of_ne h]

def zMod_9 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → MixedSampleSpace → ZMod m) (j : κ)
    (lab : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → MixedSampleSpace → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ lab then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem zModEqE_2 (E : Option κ × G → MixedSampleSpace → ZMod m) (j : κ) (lab : G) (c : G → ZMod m) :
    zMod_9 E j lab c ∅ = E := by
  funext i o
  simp [zMod_9]

theorem zModIdentity_174 (E : Option κ × G → MixedSampleSpace → ZMod m) (j : κ) (lab : G) (c : G → ZMod m) (S : Finset G) :
    zMod_9 E j lab c (insert lab S) = zMod_9 E j lab c S := by
  funext i o
  simp only [zMod_9, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem zModEqSubmoduleZMod_3 (E : Option κ × G → MixedSampleSpace → ZMod m) (j : κ) (lab : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (halImpl : a ≠ lab) :
    zMod_9 E j lab c (insert a S) = submoduleZMod_3 (zMod_9 E j lab c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [submoduleZMod_3, zMod_9, ha, halImpl]
  · rw [submoduleZMod_3, Function.update_of_ne hi]
    obtain ⟨i1Impl, i2Impl⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [zMod_9, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem zModEqSubmoduleZMod_2 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, MeasurableCondition n (b i)) (j : κ) (lab : G)
    (heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o) (S : Finset G) :
    (IsUniformLocal fun o i => zMod_9 E j lab c S i o) ∧ w.lNeCard P n b (zMod_9 E j lab c S) = w.lNeCard P n b E ∧
      ∀ x, w.lNeCard P n b (submoduleZMod_3 (zMod_9 E j lab c S) (none, lab) (some j, lab) x) =
        w.lNeCard P n b (submoduleZMod_3 E (none, lab) (some j, lab) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hlab : ((none : Option κ), lab) ≠ (some j, lab) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [zModEqE_2]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases halImpl : a = lab
    · subst halImpl
      rw [zModIdentity_174]
      exact ih
    · rw [zModEqSubmoduleZMod_3 E j lab c ha halImpl]
      obtain ⟨hU, hM, hL⟩ := ih
      have hNeInProof : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨ZeroFreeHalfPlane.zModToFunGt hNeInProof hU _, (submoduleZModIdentity_21 w h7 hb hNeInProof (heq a halImpl) _ hU).trans hM, fun x => ?_⟩
      rw [submoduleZModIdentity_28 _ (i := (none, lab)) (j := (some j, lab)) (by simpa using halImpl) (by simp) (by simp)]
      rw [submoduleZModIdentity_21 w h7 hb hNeInProof (heq a halImpl) _ (ZeroFreeHalfPlane.zModToFunGt hlab hU x)]
      exact hL x

end Hi'iSmulMulTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem derivationIdentity_28 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, MeasurableCondition n (b i)) (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : w.ScCondition P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : MixedSampleSpace → Θ) (infinitePlaceInProof : Θ → 𝓞 L)
    (hInfinitePlaceNonneg : eventProbability (fun o => infinitePlaceInProof (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.fractionRingAlgebraMap P n (lab • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), IsUniformLocal (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = lab → E' i = E i) ∧
      w.derivationInProof.lNeCard P n b E' = w.derivationInProof.lNeCard P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.derivationInProof.lNeCard P n b (submoduleZMod_3 E' (none, lab) (some (.inr j), lab) x) =
        w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) x)) ∧
      eventProbability (fun o => submoduleZMod_31 E' (none, lab) (some (.inr j), lab) (some s) o ≠ w.fractionRingAlgebraMap P n (lab • infinitePlaceInProof (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ lab → eventProbability (fun o => E' (none, τ'') o ≠ w.fractionRingAlgebraMap P n (τ'' • infinitePlaceInProof (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', eventProbability (fun o => E' (some γ, τ'') o ≠ w.fractionRingAlgebraMap P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hE1 : IsUniformLocal fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := Hi'iSmulMulTheory.zModEqSubmoduleZMod_2 w.derivationInProof h7 b hb (.inr j) lab heq
    (fun τ'' => w.fractionRingAlgebraMap P n (τ'' • u)) E hE1 Finset.univ
  set E' := Hi'iSmulMulTheory.zMod_9 E (.inr j) lab (fun τ'' => w.fractionRingAlgebraMap P n (τ'' • u)) Finset.univ with hEImpl
  have hagreeImpl : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = lab → E' i = E i := by
    intro i hi
    funext o
    rw [hEImpl, Hi'iSmulMulTheory.zMod_9, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have homogeneousComponentMemMove : ∀ τ'', τ'' ≠ lab → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.fractionRingAlgebraMap P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [hEImpl, Hi'iSmulMulTheory.zMod_9, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.fractionRingAlgebraMap P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.fractionRingAlgebraMap P n (τ'' • V (some (.inr j)) o) →
      infinitePlaceInProof (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.fractionRingAlgebraMap P n (τ'' • u) * E (some (.inr j), τ'') o = w.fractionRingAlgebraMap P n (τ'' • infinitePlaceInProof (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.mulIdentity_25 hP]
  have bound : ∀ τ'', eventProbability (fun o => E (none, τ'') o + w.fractionRingAlgebraMap P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.fractionRingAlgebraMap P n (τ'' • infinitePlaceInProof (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_5 (hE.2 none τ'')
          (ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_10 (hE.2 (some (.inr j)) τ'') hInfinitePlaceNonneg) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.fractionRingAlgebraMap P n (lab • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, hagreeImpl, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, lab) = E (none, lab) := hagreeImpl _ (Or.inr rfl)
    have h1 : E' (some (.inr j), lab) = E (some (.inr j), lab) := hagreeImpl _ (Or.inl (by simp))
    have hs : (((w.fractionRingAlgebraMap P n (lab • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.fractionRingAlgebraMap P n (lab • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [submoduleZMod_31, Option.elim, h0, h1, hs]
    exact bound lab
  · intro τ'' hτ
    simp only [homogeneousComponentMemMove τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [hagreeImpl (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end ZeroFreeHalfPlane.Field.QuantitativeImpl
