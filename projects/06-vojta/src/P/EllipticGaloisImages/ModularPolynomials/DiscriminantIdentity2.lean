module

public import P.EllipticGaloisImages.ModularPolynomials.OfComplexEqAdd
public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition
import P.EllipticGaloisImages.ModularPolynomials.ProdCoeSortProdEquivEq
import P.EllipticGaloisImages.ModularPolynomials.SizeBound

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

variable {l : ℕ}

private lemma hasSumIff_3 {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ} :
    HasSumAlgebraMapCondition N a c f ↔ ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam N τ ^ n)
      (Function.Periodic.qParam N τ ^ a * f τ) := by
  simp only [HasSumAlgebraMapCondition, Algebra.algebraMap_self, RingHom.id_apply]

private lemma summablePeriodic {N a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hN : 0 < N) (h : HasSumAlgebraMapCondition N a c f) (τ : ℍ) :
    Summable fun n ↦ ‖c n * Function.Periodic.qParam N τ ^ n‖ := by
  rw [hasSumIff_3] at h
  let σ : ℍ := ⟨((τ.im / 2 : ℝ) : ℂ) * Complex.I, by simpa using τ.im_pos⟩
  set w := Function.Periodic.qParam N σ
  set z := Function.Periodic.qParam N τ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hzw : ‖z‖ < ‖w‖ := by
    simp only [z, w, Function.Periodic.norm_qParam, Real.exp_lt_exp]
    have hσ : (σ : ℂ).im = τ.im / 2 := by simp [σ]
    rw [hσ, coe_im]
    have := τ.im_pos
    apply div_lt_div_of_pos_right _ hN'
    nlinarith [Real.pi_pos]
  obtain ⟨C, hC⟩ := exists_norm_le_of_cauchySeq (h σ).tendsto_sum_nat.cauchySeq
  have hw : 0 < ‖w‖ := (norm_nonneg z).trans_lt hzw
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hw).mpr hzw)).mul_left C)
  calc ‖c n * z ^ n‖ = ‖c n * w ^ n‖ * (‖z‖ / ‖w‖) ^ n := by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, div_pow]
        field_simp
    _ ≤ C * (‖z‖ / ‖w‖) ^ n := by gcongr; exact hC n

private lemma subBound_53 {N a b : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (h : HasSumAlgebraMapCondition N a c f) (hab : a ≤ b) :
    HasSumAlgebraMapCondition N b (fun n ↦ if b - a ≤ n then c (n - (b - a)) else 0) f := by
  rw [hasSumIff_3] at h ⊢
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((add_left_injective (b - a)).hasSum_iff fun n hn ↦ ?_).mp ?_
  · have hn' : n < b - a := by
      by_contra hnk
      exact hn ⟨n - (b - a), by simp only; omega⟩
    simp [show ¬b - a ≤ n by omega]
  · have hb : b = (b - a) + a := by omega
    convert (h τ).mul_left (z ^ (b - a)) using 1
    · ext n
      simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
        Nat.add_sub_cancel, pow_add]
      ring
    · rw [hb, pow_add, Nat.add_sub_cancel]
      ring

private lemma qParamInProof_3 {N a : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ}
    (hf : HasSumAlgebraMapCondition N a c f) (hg : HasSumAlgebraMapCondition N a d g) :
    HasSumAlgebraMapCondition N a (fun n ↦ c n - d n) fun τ ↦ f τ - g τ := by
  rw [hasSumIff_3] at hf hg ⊢
  intro τ
  convert (hf τ).sub (hg τ) using 1
  · ext n
    ring
  · ring

private lemma sumMemAntidiagonal {N a b : ℕ} {c d : ℕ → ℂ} {f g : ℍ → ℂ} (hN : 0 < N)
    (hf : HasSumAlgebraMapCondition N a c f) (hg : HasSumAlgebraMapCondition N b d g) :
    HasSumAlgebraMapCondition N (a + b) (fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2)
      fun τ ↦ f τ * g τ := by
  have sf := summablePeriodic hN hf
  have sg := summablePeriodic hN hg
  rw [hasSumIff_3] at hf hg ⊢
  intro τ
  have hQParam_4 := sf τ
  have hQParam_5 := sg τ
  set z := Function.Periodic.qParam N τ
  have htermImpl : ∀ n, ∑ p ∈ Finset.antidiagonal n, c p.1 * z ^ p.1 * (d p.2 * z ^ p.2) =
      (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, pow_add]
    ring
  have key : Summable fun n ↦ ‖(∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n‖ := by
    simpa only [htermImpl] using summable_norm_sum_mul_antidiagonal_of_summable_norm hQParam_4 hQParam_5
  have e : (z ^ a * f τ) * (z ^ b * g τ) =
      ∑' n, (∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2) * z ^ n := by
    rw [← (hf τ).tsum_eq, ← (hg τ).tsum_eq]
    simpa only [htermImpl] using tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hQParam_4 hQParam_5
  convert key.of_norm.hasSum using 1
  rw [← e, pow_add]
  ring

private lemma hasSumIteEqEq (N : ℕ) :
    HasSumAlgebraMapCondition N 0 (fun n ↦ if n = 0 then (1 : ℂ) else 0) fun _ ↦ 1 := by
  rw [hasSumIff_3]
  intro τ
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  · ext n
    split_ifs <;> simp [*]
  · simp

private lemma sumIdentity_766 {ι : Type*} {N : ℕ} (hN : 0 < N) (s : Finset ι)
    (a : ι → ℕ) (u : ι → ℂ) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, ∃ c : ℕ → ℂ, c 0 = u i ∧ HasSumAlgebraMapCondition N (a i) c (F i)) :
    ∃ c : ℕ → ℂ, c 0 = ∏ i ∈ s, u i ∧
      HasSumAlgebraMapCondition N (∑ i ∈ s, a i) c fun τ ↦ ∏ i ∈ s, F i τ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun n ↦ if n = 0 then (1 : ℂ) else 0, by simp, by simpa using hasSumIteEqEq N⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨d, hd0Impl, hd⟩ := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
    refine ⟨fun n ↦ ∑ p ∈ Finset.antidiagonal n, c p.1 * d p.2, ?_, ?_⟩
    rotate_left
    · simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
        sumMemAntidiagonal hN hc hd
    · simp [Finset.prod_insert hi, hc0, hd0Impl]

private lemma discriminantIdentity_8 {N k : ℕ} (hk : 0 < k) (w : ℍ → ℍ)
    (u : ℂ) (hu : u ≠ 0)
    (hw : ∀ τ : ℍ, Function.Periodic.qParam 1 (w τ) = u * Function.Periodic.qParam N τ ^ k) :
    ∃ c : ℕ → ℂ, c 0 = u⁻¹ ∧ HasSumAlgebraMapCondition N k c fun τ ↦ discriminantInProof_2 (w τ) := by
  obtain ⟨e, he0, -, he⟩ := hasSumIdentity
  refine ⟨fun n ↦ if k ∣ n then u⁻¹ * ((e (n / k) : ℂ) * u ^ (n / k)) else 0, by simp [he0], ?_⟩
  rw [hasSumIff_3]
  intro τ
  set z := Function.Periodic.qParam N τ
  refine ((mul_right_injective₀ hk.ne').hasSum_iff fun n hn ↦ ?_).mp ?_
  · have : ¬k ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.symm⟩
    simp [this]
  · have := (he (w τ)).mul_left u⁻¹
    rw [hw τ] at this
    convert this using 1
    · ext n
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hk]
      rw [mul_pow, ← pow_mul]
      ring
    · rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu, one_mul]

private lemma periodicIdentity (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 z = Function.Periodic.qParam l z ^ l := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma periodicIdentity_15 (hl : l ≠ 0) (z : ℂ) :
    Function.Periodic.qParam 1 (l * z) = Function.Periodic.qParam l z ^ (l * l) := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma periodicIdentity_17 (hl : l ≠ 0) (b : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((z + b) / l) =
      Function.Periodic.qParam l b * Function.Periodic.qParam l z ^ 1 := by
  have : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  simp only [Function.Periodic.qParam, pow_one, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma mulIdentity_1409 (hl : 0 < l) (τ : ℍ) :
    (ofComplexInProof_2 (l, 0, 1) τ : ℂ) = l * τ := by
  have h : ((l : ℂ) * τ + ((0 : ℕ) : ℂ)) / ((1 : ℕ) : ℂ) = l * τ := by simp
  have himImpl : 0 < ((l : ℂ) * τ).im := by
    simpa using mul_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < l) τ.im_pos
  simp only [ofComplexInProof_2]
  rw [h, ofComplex_apply_of_im_pos himImpl]

private lemma addIdentity_1228 (hl : 0 < l) (b : ℕ) (τ : ℍ) :
    (ofComplexInProof_2 (1, b, l) τ : ℂ) = (τ + b) / l := by
  have h : (((1 : ℕ) : ℂ) * τ + (b : ℂ)) / (l : ℂ) = (τ + b) / l := by simp
  have himImpl : 0 < (((τ : ℂ) + b) / l).im := by
    have : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hτ := τ.im_pos
    simp only [Complex.div_natCast_im, Complex.add_im, coe_im, Complex.natCast_im, add_zero]
    positivity
  simp only [ofComplexInProof_2]
  rw [h, ofComplex_apply_of_im_pos himImpl]

private lemma insertIdentity_9 (hl : l.Prime) :
    divisorsAntidiagonalBiUnion l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
  ext ⟨a, b, d⟩
  simp only [divisorsAntidiagonalBiUnion, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range,
    Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a', d', ⟨sumBound, -⟩, x, hx, rfl, rfl, rfl⟩
    rcases hl.eq_one_or_self_of_dvd a' ⟨d', sumBound.symm⟩ with rfl | rfl
    · exact Or.inr ⟨x, by omega, rfl, rfl, by omega⟩
    · have : d' = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (sumBound.trans (mul_one a').symm)
      subst this
      exact Or.inl ⟨rfl, by omega, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨x, hx, rfl, rfl, rfl⟩)
    · exact ⟨_, _, ⟨mul_one _, hl.ne_zero⟩, 0, one_pos, rfl, rfl, rfl⟩
    · exact ⟨_, _, ⟨one_mul _, hl.ne_zero⟩, x, hx, rfl, rfl, rfl⟩

private lemma discriminantIdentity_11 (hl : 1 < l) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ HasSumAlgebraMapCondition l (l * l) c
      fun τ ↦ discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (l, 0, 1) τ) := by
  have hAlgebraMapNeZero : 0 < l := by omega
  obtain ⟨c, -, hc⟩ := discriminantIdentity_8 (N := l) hAlgebraMapNeZero (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, periodicIdentity hAlgebraMapNeZero.ne']
  obtain ⟨d, hd0Impl, hd⟩ := discriminantIdentity_8 (N := l) (k := l * l)
    (Nat.mul_pos hAlgebraMapNeZero hAlgebraMapNeZero) (ofComplexInProof_2 (l, 0, 1)) 1 one_ne_zero fun τ ↦ by
      rw [one_mul, mulIdentity_1409 hAlgebraMapNeZero, periodicIdentity_15 hAlgebraMapNeZero.ne']
  have hlt : l < l * l := Nat.lt_mul_self_iff.mpr hl
  refine ⟨_, ?_, qParamInProof_3 (subBound_53 hc (Nat.le_mul_self l)) hd⟩
  simp [Nat.sub_ne_zero_of_lt hlt, hd0Impl]

private lemma discriminantIdentity_9 (hl : 1 < l) (b : ℕ) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ HasSumAlgebraMapCondition l l c
      fun τ ↦ discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (1, b, l) τ) := by
  have hAlgebraMapNeZero : 0 < l := by omega
  obtain ⟨c, hc0, hc⟩ := discriminantIdentity_8 (N := l) hAlgebraMapNeZero (fun τ ↦ τ) 1
    one_ne_zero fun τ ↦ by rw [one_mul, periodicIdentity hAlgebraMapNeZero.ne']
  obtain ⟨d, -, hd⟩ := discriminantIdentity_8 (N := l) (k := 1) one_pos
    (ofComplexInProof_2 (1, b, l)) _ (Function.Periodic.qParam_ne_zero _) fun τ ↦ by
      rw [addIdentity_1228 hAlgebraMapNeZero, periodicIdentity_17 hAlgebraMapNeZero.ne']
  refine ⟨_, ?_, qParamInProof_3 hc (subBound_53 hd hAlgebraMapNeZero)⟩
  simp [show l - 1 ≠ 0 by omega, hc0]

theorem discriminantIdentity_4 (hl : l.Prime) :
    ∃ c : ℕ → ℂ, c 0 = -1 ∧ HasSumAlgebraMapCondition 1 (2 * l) c
      fun τ ↦ ∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ)) := by
  have hAlgebraMapNeZero : 0 < l := hl.pos
  have hl1Impl : 1 < l := hl.one_lt
  set F : ℍ → ℂ := fun τ ↦ ∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))
  obtain ⟨e, he0, he⟩ : ∃ e : ℕ → ℂ, e 0 = -1 ∧ HasSumAlgebraMapCondition l (l * (2 * l)) e F := by
    have hnot : (l, 0, 1) ∉ (Finset.range l).image fun b ↦ (1, b, l) := by
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_exists, not_and]
      intro b _ h
      omega
    have hinj : Function.Injective fun b : ℕ ↦ (1, b, l) := fun b b' h ↦ by
      simpa using h
    have hF : F = fun τ ↦ (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (l, 0, 1) τ)) *
        ∏ b ∈ Finset.range l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (1, b, l) τ)) := by
      ext τ
      simp only [F, insertIdentity_9 hl, Finset.prod_insert hnot, Finset.prod_image
        fun b _ b' _ h ↦ hinj h]
    obtain ⟨c, hc0, hc⟩ := discriminantIdentity_11 hl1Impl
    obtain ⟨d, hd0Impl, hd⟩ := sumIdentity_766 hAlgebraMapNeZero (Finset.range l) (fun _ ↦ l)
      (fun _ ↦ 1) (fun b τ ↦ discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 (1, b, l) τ))
      fun b _ ↦ discriminantIdentity_9 hl1Impl b
    have valuationWithZero_4 : l * l + ∑ _b ∈ Finset.range l, l = l * (2 * l) := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      ring
    rw [hF, ← valuationWithZero_4]
    refine ⟨_, ?_, sumMemAntidiagonal hAlgebraMapNeZero hc hd⟩
    simp [hc0, hd0Impl]
  have hT : ∀ τ, F (ModularGroup.T • τ) = F τ := by
    have hP : ∀ τ, F τ = (discriminantInProof_3 l τ).eval (discriminantInProof_2 τ) := fun τ ↦ by
      simp [F, discriminantInProof_3, Polynomial.eval_prod]
    intro τ
    rw [hP, hP, prodCoeSortProdEquivEq, discriminantIdentity]
  have hq := he.sizeBound hAlgebraMapNeZero hT
  rw [Nat.mul_div_cancel_left _ hAlgebraMapNeZero] at hq
  exact ⟨_, by simp [he0], hq⟩

end UpperHalfPlaneMatrixGroupsTheory_2
