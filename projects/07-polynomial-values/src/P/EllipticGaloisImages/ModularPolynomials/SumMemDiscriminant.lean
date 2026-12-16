module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition
import P.EllipticGaloisImages.ModularPolynomials.UnivMembership
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

open Function.Periodic

private lemma sumEqDivisorsAntidiagonal (m : ℕ) (F : ℕ × ℕ × ℕ → ℂ) :
    ∑ x ∈ divisorsAntidiagonalBiUnion m, F x =
      ∑ ad ∈ m.divisorsAntidiagonal, ∑ b ∈ Finset.range ad.2, F (ad.1, b, ad.2) := by
  unfold divisorsAntidiagonalBiUnion
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ad _ ↦ ?_
    rw [Finset.sum_image]
    intro b _ b' _ h
    simpa using h
  · intro ad _ addLtR _ hNeInProof
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_range] at hx hx'
    obtain ⟨b, _, rfl⟩ := hx
    obtain ⟨b', _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    exact hNeInProof (Prod.ext h.1.symm h.2.2.symm)

private lemma multisetEqPow (x : ℂ) (r : ℕ) : (Multiset.replicate r x).esymm r = x ^ r := by
  have h := Multiset.powersetCard_self (Multiset.replicate r x)
  rw [Multiset.card_replicate] at h
  simp [Multiset.esymm, h, Multiset.prod_replicate]

private lemma rangeIdentity_173 (d k : ℕ) (hd : d ≠ 0) :
    ∑ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I / d) ^ (b * k) =
      if d ∣ k then (d : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp d hd
  have e : ∀ b ∈ Finset.range d, Complex.exp (2 * Real.pi * Complex.I / d) ^ (b * k) =
      (Complex.exp (2 * Real.pi * Complex.I / d) ^ k) ^ b :=
      fun b _ ↦ by rw [← pow_mul, Nat.mul_comm b k]
  rw [Finset.sum_congr rfl e]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd k).2 h]
    simp
  · have h1 : Complex.exp (2 * Real.pi * Complex.I / d) ^ k ≠ 1 :=
      fun h' ↦ h ((hζ.pow_eq_one_iff_dvd k).1 h')
    have h2 : (Complex.exp (2 * Real.pi * Complex.I / d) ^ k) ^ d = 1 := by
      rw [← pow_mul, Nat.mul_comm k d, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

private lemma periodicIdentity_2 (d : ℕ) (hd : d ≠ 0) (z : ℂ) : qParam (d : ℝ) z ^ d = qParam 1 z := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qParamEqExp_4 (a b d : ℕ) (hd : d ≠ 0) (z : ℂ) :
    qParam 1 (((a : ℂ) * z + b) / d) =
      Complex.exp (2 * Real.pi * Complex.I / d) ^ b * qParam (d : ℝ) z ^ a := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private def qParamInProof_4 (D : ℕ → ℤ) (r a d N : ℕ) : ℤ :=
  if a ∣ N ∧ r * (d ^ 2 - 1) ≤ d * (N / a) then d * D (d * (N / a) - r * (d ^ 2 - 1)) else 0

private lemma hasSumMemRange_2 {r : ℕ} {D : ℕ → ℤ}
    (hD : ∀ w : ℍ, HasSum (fun n ↦ (D n : ℂ) * qParam 1 w ^ n) (qParam 1 w ^ r * discriminantInProof_2 w ^ r))
    {m a d : ℕ} (sumBound : a * d = m) (hm : m ≠ 0) (τ : ℍ) :
    HasSum (fun N ↦ (qParamInProof_4 D r a d N : ℂ) * qParam 1 τ ^ N)
      (qParam 1 τ ^ (r * m) * ∑ b ∈ Finset.range d, discriminantInProof_2 (ofComplexInProof_2 (a, b, d) τ) ^ r) := by
  have ha : a ≠ 0 := by rintro rfl; exact hm (by rw [← sumBound, zero_mul])
  have hd : d ≠ 0 := by rintro rfl; exact hm (by rw [← sumBound, mul_zero])
  have tgInProof : Complex.exp (2 * Real.pi * Complex.I / d) ^ d = 1 :=
    (Complex.isPrimitiveRoot_exp d hd).pow_eq_one
  have cardLeOfAddLeRight : qParam (d : ℝ) τ ^ d = qParam 1 τ := periodicIdentity_2 d hd τ
  generalize hζ : Complex.exp (2 * Real.pi * Complex.I / d) = ζ at tgInProof
  generalize ht : qParam (d : ℝ) τ = t at cardLeOfAddLeRight
  generalize hq : qParam 1 (τ : ℂ) = q at cardLeOfAddLeRight ⊢
  generalize hβ : r * (d ^ 2 - 1) = β
  have hPowIdentity_168 : r + β = r * d ^ 2 := by
    have h1 : d ^ 2 - 1 + 1 = d ^ 2 :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hd))
    rw [← hβ]
    calc r + r * (d ^ 2 - 1) = r * (d ^ 2 - 1 + 1) := by ring
      _ = r * d ^ 2 := by rw [h1]
  have hb : ∀ b ∈ Finset.range d, HasSum (fun n ↦ (D n : ℂ) * t ^ (a * (n + β)) * ζ ^ (b * (n + β)))
      (q ^ (r * m) * discriminantInProof_2 (ofComplexInProof_2 (a, b, d) τ) ^ r) := by
    intro b hb
    have hw : qParam 1 (ofComplexInProof_2 (a, b, d) τ : ℂ) = ζ ^ b * t ^ a := by
      rw [ofComplexEqAdd (mulIff_5.2 ⟨sumBound, hm, Finset.mem_range.1 hb⟩), qParamEqExp_4 a b d hd,
        hζ, ht]
    have key : ζ ^ (b * β) * t ^ (a * β) * (ζ ^ b * t ^ a) ^ r = q ^ (r * m) := by
      have e1 : ζ ^ (b * β) * t ^ (a * β) * (ζ ^ b * t ^ a) ^ r =
          ζ ^ (b * (r + β)) * t ^ (a * (r + β)) := by ring
      have e2 : ζ ^ (b * (r * d ^ 2)) = (ζ ^ d) ^ (b * r * d) := by rw [← pow_mul]; ring_nf
      rw [e1, hPowIdentity_168, e2, tgInProof, one_pow, one_mul, ← cardLeOfAddLeRight, ← sumBound, ← pow_mul]
      ring_nf
    have h := (hD (ofComplexInProof_2 (a, b, d) τ)).mul_left (ζ ^ (b * β) * t ^ (a * β))
    rw [hw] at h
    convert h using 1
    · funext n
      ring
    · rw [← key]
      ring
  have hg := hasSum_sum hb
  rw [← Finset.mul_sum] at hg
  have hg' : HasSum (fun n ↦ (D n : ℂ) * t ^ (a * (n + β)) * (if d ∣ n + β then (d : ℂ) else 0))
      (q ^ (r * m) * ∑ b ∈ Finset.range d, discriminantInProof_2 (ofComplexInProof_2 (a, b, d) τ) ^ r) := by
    convert hg using 1
    funext n
    rw [← Finset.mul_sum, ← rangeIdentity_173 d (n + β) hd, hζ]
  set g := fun n : ℕ ↦ (D n : ℂ) * t ^ (a * (n + β)) * (if d ∣ n + β then (d : ℂ) else 0)
  set f := fun N : ℕ ↦ (qParamInProof_4 D r a d N : ℂ) * q ^ N
  have hfg : ∀ n, d ∣ n + β → f (a * ((n + β) / d)) = g n := by
    rintro n ⟨k, hk⟩
    have hle : β ≤ d * k := hk ▸ Nat.le_add_left β n
    have hsub : d * k - β = n := by rw [← hk, Nat.add_sub_cancel]
    simp only [f, g, hk, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd), qParamInProof_4, hβ,
      Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero ha), dvd_mul_right, true_and, hle,
      hsub, ↓reduceIte]
    rw [← cardLeOfAddLeRight]
    push_cast
    ring
  have hdvd : ∀ n, g n ≠ 0 → d ∣ n + β := by
    intro n hn
    by_contra h
    exact hn (by simp only [g, h, ↓reduceIte, mul_zero])
  rw [hasSum_iff_hasSum_of_ne_zero_bij (g := g) (fun x ↦ a * ((x.1 + β) / d))]
  · exact hg'
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨k, hk⟩ := hdvd x hx
    obtain ⟨l, hl⟩ := hdvd y hy
    simp only [hk, hl, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hxy
    have existsDenCast : k = l := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha) hxy
    subst existsDenCast
    apply Subtype.ext
    change x = y
    omega
  · intro N hN
    have hN' : qParamInProof_4 D r a d N ≠ 0 :=
      fun h ↦ hN (by simp only [f, h, Int.cast_zero, zero_mul])
    unfold qParamInProof_4 at hN'
    rw [hβ] at hN'
    split_ifs at hN' with hc
    · obtain ⟨⟨s, rfl⟩, hle⟩ := hc
      rw [Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero ha)] at hle
      have hn : d * s - β + β = d * s := Nat.sub_add_cancel hle
      have hfsImpl := hfg (d * s - β) ⟨s, hn⟩
      rw [hn, Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero hd)] at hfsImpl
      refine ⟨⟨d * s - β, ?_⟩, ?_⟩
      · rw [Function.mem_support, ← hfsImpl]
        exact hN
      · simp only [hn, Nat.mul_div_cancel_left s (Nat.pos_of_ne_zero hd)]
    · exact absurd rfl hN'
  · rintro ⟨x, hx⟩
    exact hfg x (hdvd x hx)

theorem sumMemDiscriminant (m r : ℕ) :
    ∃ c : ℕ → ℤ, HasSumAlgebraMapCondition 1 (r * m) c
      fun τ ↦ ∑ x ∈ divisorsAntidiagonalBiUnion m, discriminantInProof_2 (ofComplexInProof_2 x τ) ^ r := by
  obtain ⟨C, -, -, hC⟩ := hasSumIdentity
  have hj : HasSumAlgebraMapCondition 1 1 C discriminantInProof_2 := fun τ ↦ by
    simpa using hC τ
  obtain ⟨D, -, hD⟩ := HasSumAlgebraMapCondition.univMembership_3 (ι := Fin r) (⊤ : Ideal ℤ)
    (F := fun _ ↦ discriminantInProof_2) (c := fun _ ↦ C) (fun _ _ ↦ Submodule.mem_top) (fun _ ↦ hj) r
  have hD' : ∀ w : ℍ, HasSum (fun n ↦ (D n : ℂ) * qParam 1 w ^ n)
      (qParam 1 w ^ r * discriminantInProof_2 w ^ r) := by
    intro w
    have h := hD w
    simp only [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      multisetEqPow, mul_one, Nat.cast_one, algebraMap_int_eq, eq_intCast] at h
    exact h
  refine ⟨fun N ↦ ∑ ad ∈ m.divisorsAntidiagonal, qParamInProof_4 D r ad.1 ad.2 N, fun τ ↦ ?_⟩
  have h := hasSum_sum fun ad (sumBound : ad ∈ m.divisorsAntidiagonal) ↦
    hasSumMemRange_2 hD' (Nat.mem_divisorsAntidiagonal.1 sumBound).1
      (Nat.mem_divisorsAntidiagonal.1 sumBound).2 τ
  rw [← Finset.mul_sum, ← sumEqDivisorsAntidiagonal m fun x ↦ discriminantInProof_2 (ofComplexInProof_2 x τ) ^ r] at h
  simpa [Finset.sum_mul] using h

end UpperHalfPlaneMatrixGroupsTheory_2
