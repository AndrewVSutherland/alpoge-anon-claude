import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.EllipticTranscendence.UnlikelyIntersections.DerivIdealSheafIteratePowLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

namespace AbcRadicalMonoTheory

open ModularRelationBounds JInvariantUnlikelyIntersections UnlikelyIntersections MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem zeroLocusIff {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem yMembership_8 {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ JInvariantUnlikelyIntersections.mvPolynomialAeval_3 q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (zeroLocusIff hq 1 fun y hy => absurd hy (h y)))

def polynomialMvPolynomial_6 (phi : MvPolynomialAevalCondition_5) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem phiIff (phi : MvPolynomialAevalCondition_5) {N : ℕ} (h : 1 ≤ N) : (polynomialMvPolynomial_6 phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (polynomialMvPolynomial_6 phi N) = 0 ↔ DiscriminantCondition N x y := by
  unfold polynomialMvPolynomial_6; rw [dif_pos h]; exact (phi N h).choose_spec

theorem phiLePow (phi : MvPolynomialAevalCondition_5) (N : ℕ) : (polynomialMvPolynomial_6 phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (phiIff phi h).1
  · unfold polynomialMvPolynomial_6; rw [dif_neg h]; simp

def matrixMvPolynomial_3 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem aevalIdentity_709 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (matrixMvPolynomial_3 i k P) = aeval ![y i, y k] P := by
  unfold matrixMvPolynomial_3
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem totalDegreeBound_67 {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (matrixMvPolynomial_3 i k P).totalDegree ≤ P.totalDegree := by
  unfold matrixMvPolynomial_3
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem coeffMembership_19 {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (matrixMvPolynomial_3 i k P).coeff m ∈ (K : Set ℂ) := by
  unfold matrixMvPolynomial_3
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem genBound_3 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem genMembership_3 {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def submoduleInProof_86 (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def submoduleInProof_51 (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := submoduleInProof_86 ν A D n e ^ (32 * zilberPinkHeightsIdentity B)

theorem valueNeZero (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact xBound 3 (n + 8)
  omega

theorem monotoneSubmodule_8 {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (submoduleInProof_86 ν A D n) := fun a b hab => by
  unfold submoduleInProof_86; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem eLeSubmodule {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ submoduleInProof_86 ν A D n e := by
  unfold submoduleInProof_86
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (valueNeZero n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem idealLeValuationBound (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem powBoundInProof_1534 {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (powBoundInProof_1534 hg δ j).trans (hg _)

theorem unfoldInProof_5 {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : MvPolynomialEvalCondition_10 K e q)
    (he : e ≤ e') : MvPolynomialEvalCondition_10 K e' q := by
  unfold MvPolynomialEvalCondition_10 at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, hvImpl, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, hvImpl, hc⟩

theorem unfoldInProof_13 {X Y : ℝ} {x : ℂ} (h : DiscriminantCondition_3 X x) (hXY : X ≤ Y) : DiscriminantCondition_3 Y x := by
  unfold DiscriminantCondition_3 at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, e3Impl, e4⟩ := h
  exact ⟨τ, a, b, c, e1, e2, e3Impl, e4.trans hXY⟩

end

end AbcRadicalMonoTheory

open ModularRelationBounds JInvariantUnlikelyIntersections UnlikelyIntersections MvPolynomial AbcRadicalMonoTheory

attribute [local instance] Classical.propDecidable in
theorem adjoinEqTop_3 : IntermediateFieldIdealCondition_3 → IdealMvPolynomialCondition_5 → MvPolynomialAevalCondition_5 → IntermediateFieldIdealCondition → IntermediateFieldIdealCondition_2 := by
  intro tree oneMemPow phi subMemU A B ν n δ D K p hyp hFG hNatDegreeIdentity_20 hAddEqFieldSimp_4 hCutEqMin
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (M := K₀)
    omega
  have hk : 1 ≤ zilberPinkHeightsIdentity B := Nat.succ_le_of_lt (by unfold zilberPinkHeightsIdentity; positivity)
  have hVleImpl : ∀ e, e ≤ submoduleInProof_86 ν A D n e := eLeSubmodule hyp.le hA hD n
  have hMonotoneEqMono : Monotone (submoduleInProof_86 ν A D n) := monotoneSubmodule_8 hyp.mono A D n
  have hfm : Monotone (submoduleInProof_51 ν A B D n) := fun a b hab => Nat.pow_le_pow_left (hMonotoneEqMono hab) _
  have hfl : ∀ x, x ≤ submoduleInProof_51 ν A B D n x := fun x =>
    (hVleImpl x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => submoduleInProof_51 ν A B D n e ^ 2 ^ (n + 5)) = rangeEqD ν A B D n := by
    funext e
    show (submoduleInProof_86 ν A D n e ^ (32 * zilberPinkHeightsIdentity B)) ^ 2 ^ (n + 5) = submoduleInProof_86 ν A D n e ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10))
    have hex : 32 * zilberPinkHeightsIdentity B * 2 ^ (n + 5) = zilberPinkHeightsIdentity B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have hSuccAbove : ∀ x, x ≤ rangeEqD ν A B D n x := fun x => by
    show x ≤ submoduleInProof_86 ν A D n x ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10))
    exact (hVleImpl x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → MvPolynomialEvalCondition_10 (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ submoduleInProof_51 ν A B D n e ∧
        (∀ F ∈ Fs, subringInProof_3 (K : Set ℂ) (submoduleInProof_51 ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | NcardUnivCondition polynomialMvPolynomial_2 p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' hdegImpl
    have h2VImpl : 2 ≤ submoduleInProof_86 ν A D n e := (hAddEqFieldSimp_4.trans he).trans (hVleImpl e)
    have hW : submoduleInProof_86 ν A D n e ≤ submoduleInProof_86 ν A D n e ^ (2 * zilberPinkHeightsIdentity B) := Nat.le_self_pow (by omega) _
    set V := submoduleInProof_86 ν A D n e with hVdef
    set W := V ^ (2 * zilberPinkHeightsIdentity B) with hWdef
    have hX : Xb ν A B D n e = W := rfl
    have hfe : submoduleInProof_51 ν A B D n e = V ^ (32 * zilberPinkHeightsIdentity B) := rfl
    have hSubmoduleEqBy_12 : W ^ 16 ≤ submoduleInProof_51 ν A B D n e := by
      rw [hfe, hWdef, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hAddIdentity_15 : 2 ≤ W := h2VImpl.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => matrixMvPolynomial_3 x.1 x.2.1 (polynomialMvPolynomial_6 phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := hNatDegreeIdentity_20.trans (he.trans ((hVleImpl e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ hAddIdentity_15
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ hAddIdentity_15
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ hAddIdentity_15
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have e3Impl : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have e4 : W * W = W ^ 2 := by ring
            rw [e3Impl]; rw [e1] at a1; rw [e2] at a2; rw [e4] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ submoduleInProof_51 ν A B D n e := hSubmoduleEqBy_12
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have hNeInProof : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := genBound_3 (K : Set ℂ) δ p q' hnq
        refine ⟨⟨hNeInProof, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨hNeInProof, ?_, Finset.subset_univ _, coeffMembership_19 K i k' _⟩, hnq⟩
        calc (matrixMvPolynomial_3 i k' (polynomialMvPolynomial_6 phi N)).totalDegree ≤ 2 * N ^ 4 := (totalDegreeBound_67 _ _ _).trans (phiLePow phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ hAddIdentity_15
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ submoduleInProof_51 ν A B D n e := hSubmoduleEqBy_12
    · intro q hq hlt
      have hQMembership_3 : NcardUnivCondition polynomialMvPolynomial_2 p q := hq
      unfold NcardUnivCondition at hQMembership_3
      obtain ⟨hqp, hpq, hopt⟩ := hQMembership_3
      by_cases hpq' : p ≤ q'
      · have hd := hopt q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, hallImpl, hnot⟩ :=
          oneMemPow A B ν n e D K q' q hyp hFG (hAddEqFieldSimp_4.trans he) hq' hqp hlt.le hdegImpl hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := yMembership_8 hqp
          obtain ⟨τ, τ', h1, -, -⟩ := hallImpl y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (phiIff phi hN1).2
        refine ⟨matrixMvPolynomial_3 i k' (polynomialMvPolynomial_6 phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← aevalIdentity_709]
            exact hy _ hmem
        · exact zeroLocusIff hqp _ fun y hy => by rw [aevalIdentity_709, hspec]; exact hallImpl y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra hNeInProof
          push Not at hNeInProof
          apply hpq'
          unfold MvPolynomialEvalCondition_9 at hCutEqMin
          rw [hCutEqMin]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => hNeInProof F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := genMembership_3 (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, hdegImpl⟩ := tree n δ K (submoduleInProof_51 ν A B D n) {q | NcardUnivCondition polynomialMvPolynomial_2 p q} hNatDegreeIdentity_20 hAddEqFieldSimp_4 hfm hfl
    (fun q hq => by have hQMembership_3 : NcardUnivCondition polynomialMvPolynomial_2 p q := hq; unfold NcardUnivCondition at hQMembership_3; exact hQMembership_3.1) hsep
  rw [hg] at hcard hdegImpl
  set u := (rangeEqD ν A B D n)^[n + 1] δ with hu
  have hIsUnitIdentity_3 : δ ≤ u := powBoundInProof_1534 hSuccAbove δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (rangeEqD ν A B D n)^[n + 2] δ = rangeEqD ν A B D n u := Function.iterate_succ_apply' _ _ _
  have hOneIdentity_15 : 1 ≤ submoduleInProof_86 ν A D n u := hu1.trans (hVleImpl u)
  have hnuImpl : rangeEqD ν A B D n u = submoduleInProof_86 ν A D n u ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ rangeEqD ν A B D n u := by
    rw [hnuImpl]
    calc u ^ (n + 1) ^ 2 ≤ submoduleInProof_86 ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (hVleImpl u) _
      _ ≤ submoduleInProof_86 ν A D n u ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hOneIdentity_15
          ((idealLeValuationBound n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ zilberPinkHeightsIdentity B ≤ rangeEqD ν A B D n u := by
    rw [hnuImpl]
    have h1 : 2 * A * D * u ≤ submoduleInProof_86 ν A D n u := by
      unfold submoduleInProof_86
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (valueNeZero n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ zilberPinkHeightsIdentity B ≤ submoduleInProof_86 ν A D n u ^ zilberPinkHeightsIdentity B := Nat.pow_le_pow_left h1 _
      _ ≤ submoduleInProof_86 ν A D n u ^ (zilberPinkHeightsIdentity B * 2 ^ (n + 10)) := Nat.pow_le_pow_right hOneIdentity_15
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold FormsNcardCondition
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have hQMembership_3 : NcardUnivCondition polynomialMvPolynomial_2 p q := hq
  have hqp : q.IsPrime := by unfold NcardUnivCondition at hQMembership_3; exact hQMembership_3.1
  have hDLtQ := hdegImpl q hQMembership_3
  obtain ⟨hcmImpl, hmodImpl⟩ := subMemU A B n u D K q hA hyp.abc hFG hu1 hqp hDLtQ
  exact ⟨unfoldInProof_5 hDLtQ ((hSuccAbove u)), fun i c hc hx => unfoldInProof_13 (hcmImpl i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (hmodImpl i k N h1 h2).trans hb2⟩

end ModularOptimalSubvarieties
