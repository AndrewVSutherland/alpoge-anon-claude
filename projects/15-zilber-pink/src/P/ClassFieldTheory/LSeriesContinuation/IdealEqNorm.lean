import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.IdealEqUnits

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem idealIffIsPrincipal (β : 𝓞 K) (hβ : β ≠ 0) (P : Ideal (𝓞 K)) :
    (Ideal.span {β} * P).IsPrincipal ↔ P.IsPrincipal := by
  have hNeInProof : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  constructor
  · intro h
    set y := Submodule.IsPrincipal.generator (Ideal.span {β} * P) with hydef
    have hy : Ideal.span {y} = Ideal.span {β} * P := Ideal.span_singleton_generator _
    have hyP : y ∈ Ideal.span {β} * P := Submodule.IsPrincipal.generator_mem _
    have hle : Ideal.span {β} * P ≤ Ideal.span {β} :=
      Ideal.mul_le_inf.trans inf_le_left
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hle hyP)
    have hP : P = Ideal.span {a} := by
      apply mul_left_cancel₀ hNeInProof
      rw [← hy, ← ha, mul_comm a β, Ideal.span_singleton_mul_span_singleton]
    rw [hP]
    exact ⟨⟨a, rfl⟩⟩
  · intro h
    have hP : P = Ideal.span {Submodule.IsPrincipal.generator P} :=
      (Ideal.span_singleton_generator P).symm
    rw [hP, Ideal.span_singleton_mul_span_singleton]
    exact ⟨⟨_, rfl⟩⟩

theorem idealEqNorm (β : 𝓞 K) (hβ : β ≠ 0) (J : (Ideal (𝓞 K))⁰) (W : K → ℂ)
    (hW : ∀ (ε : (𝓞 K)ˣ) (x : K), W ((ε : 𝓞 K) * x) = W x) (s : ℂ) :
    mixedEmbeddingFundamentalCone (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) : Set K) W s =
      ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) ^ (-s) *
        mixedEmbeddingFundamentalCone (((J : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) : Set K)
          (fun x ↦ W ((β : K) * x)) s := by
  classical
  have hNeInProof : Ideal.span {β} ≠ (⊥ : Ideal (𝓞 K)) := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  set f : Ideal (𝓞 K) → ℂ := fun I ↦
    if h : I.IsPrincipal then W ((Submodule.IsPrincipal.generator I : 𝓞 K) : K) else 0 with hfdefImpl
  have hf : ∀ a : 𝓞 K, a ≠ 0 → W (a : K) = f (Ideal.span {a}) := by
    intro a _
    have hp : (Ideal.span {a}).IsPrincipal := ⟨⟨a, rfl⟩⟩
    simp only [hfdefImpl, hp, ↓reduceDIte]
    have hg := Submodule.IsPrincipal.span_singleton_generator (Ideal.span {a})
    obtain ⟨u, hu⟩ := (Ideal.span_singleton_eq_span_singleton.mp hg)
    have hau : (a : K) = ((u : 𝓞 K) : K) *
        ((Submodule.IsPrincipal.generator (Ideal.span {a}) : 𝓞 K) : K) := by
      have hu' := congrArg (fun x : 𝓞 K ↦ (x : K)) hu
      rw [← hu']; push_cast; ring
    rw [hau, hW]
  have hf' : ∀ a : 𝓞 K, a ≠ 0 →
      (fun x ↦ W ((β : K) * x)) (a : K) = (fun I ↦ f (Ideal.span {β} * I)) (Ideal.span {a}) := by
    intro a ha
    simp only
    rw [Ideal.span_singleton_mul_span_singleton, ← hf (β * a) (mul_ne_zero hβ ha)]
    push_cast; rfl
  have hJ' : Ideal.span {β} * (J : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hNeInProof (nonZeroDivisors.coe_ne_zero J))
  have hL := idealEqUnits ⟨_, hJ'⟩ W f hf s
  have hR := idealEqUnits J (fun x ↦ W ((β : K) * x)) (fun I ↦ f (Ideal.span {β} * I)) hf' s
  change mixedEmbeddingFundamentalCone (((Ideal.span {β} * (J : Ideal (𝓞 K)) : Ideal (𝓞 K)) :
      FractionalIdeal (𝓞 K)⁰ K) : Set K) W s = _ at hL
  rw [hL, hR]
  have hN : ((|Algebra.norm ℚ (β : K)| : ℝ) : ℂ) = ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Complex.ofReal_natCast,
      Nat.cast_natAbs, Int.cast_abs]
    push_cast
    rfl
  let g : {P' : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ P' ∧ (P' : Ideal (𝓞 K)).IsPrincipal} →
      {P : (Ideal (𝓞 K))⁰ // (Ideal.span {β} * (J : Ideal (𝓞 K))) ∣ P ∧
        (P : Ideal (𝓞 K)).IsPrincipal} := fun P' ↦
    ⟨⟨Ideal.span {β} * P', mem_nonZeroDivisors_of_ne_zero
      (mul_ne_zero hNeInProof (nonZeroDivisors.coe_ne_zero P'.1))⟩,
      mul_dvd_mul_left _ P'.2.1, (idealIffIsPrincipal β hβ _).mpr P'.2.2⟩
  have hinj : Function.Injective g := by
    intro x y h
    have h1 := congrArg (fun z ↦ ((z.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) h
    simp only [g] at h1
    exact Subtype.ext (Subtype.ext (mul_left_cancel₀ hNeInProof h1))
  have hsurj : Function.Surjective g := by
    rintro ⟨⟨P, hP0⟩, ⟨Q, hQ⟩, hPp⟩
    have hQ' : P = Ideal.span {β} * ((J : Ideal (𝓞 K)) * Q) := by
      rw [← mul_assoc]; exact hQ
    have isCoprimeIdeal_4 : (J : Ideal (𝓞 K)) * Q ∈ (Ideal (𝓞 K))⁰ := by
      refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero hP0 ?_
      rw [hQ', h0, mul_zero]
    refine ⟨⟨⟨_, isCoprimeIdeal_4⟩, dvd_mul_right _ _, (idealIffIsPrincipal β hβ _).mp ?_⟩, ?_⟩
    · rw [← hQ']; exact hPp
    · exact Subtype.ext (Subtype.ext hQ'.symm)
  let e := Equiv.ofBijective g ⟨hinj, hsurj⟩
  rw [← e.tsum_eq, hN, mul_left_comm,
    ← tsum_mul_left (a := ((Ideal.absNorm (Ideal.span {β}) : ℕ) : ℂ) ^ (-s))]
  congr 2
  funext P'
  change f (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) *
      ((Ideal.absNorm (Ideal.span {β} * ((P'.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))) : ℕ) : ℂ) ^ (-s) = _
  rw [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

end LSeriesContinuation

end DeductionImpl
