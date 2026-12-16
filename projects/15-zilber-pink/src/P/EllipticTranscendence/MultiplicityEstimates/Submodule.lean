import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.Polynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory

open MvPowerSeries IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory IsogenyEstimates.TranscendenceMethod.DerivWeierstrassPSqDerivTheory

noncomputable section

def optionEquivLeftEqZero (a b : Fin 4 → ℕ) : addSubmonoidInProof := ∏ i, nodeInProof i ^ a i * eisensteinSeriesUpperHalfPlane i ^ b i

def CastAddCondition_3 (J : Finset (Fin 4)) (K : ℕ) (a b : Fin 4 → ℕ) : Prop :=
  (∀ i, i ∉ J → a i = 0 ∧ b i = 0) ∧ ∀ i, 2 * a i + 3 * b i ≤ K

def submoduleInProof (J : Finset (Fin 4)) (K : ℕ) : Submodule ℂ addSubmonoidInProof :=
  Submodule.span ℂ {q | ∃ a b, CastAddCondition_3 J K a b ∧ q = optionEquivLeftEqZero a b}

theorem singleEqPow (a b a' b' : Fin 4 → ℕ) : optionEquivLeftEqZero (a + a') (b + b') = optionEquivLeftEqZero a b * optionEquivLeftEqZero a' b' := by
  rw [optionEquivLeftEqZero, optionEquivLeftEqZero, optionEquivLeftEqZero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, pow_add]
  ring

theorem oneIdentity_49 : optionEquivLeftEqZero 0 0 = 1 := by
  simp [optionEquivLeftEqZero]

theorem singleEqPow_3 (i : Fin 4) (a b : ℕ) :
    optionEquivLeftEqZero (Pi.single i a) (Pi.single i b) = nodeInProof i ^ a * eisensteinSeriesUpperHalfPlane i ^ b := by
  rw [optionEquivLeftEqZero, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem aevalMemDegree {J : Finset (Fin 4)} {K : ℕ} {a b : Fin 4 → ℕ} (h : CastAddCondition_3 J K a b) :
    optionEquivLeftEqZero a b ∈ submoduleInProof J K :=
  Submodule.subset_span ⟨a, b, h, rfl⟩

theorem monotoneSubmodule_4 (J : Finset (Fin 4)) : Monotone (submoduleInProof J) := by
  intro K K' hK
  refine Submodule.span_mono ?_
  rintro q ⟨a, b, ⟨h1, h2⟩, rfl⟩
  exact ⟨a, b, ⟨h1, fun i => (h2 i).trans hK⟩, rfl⟩

theorem mulMemSubmodule_7 (J : Finset (Fin 4)) (K K' : ℕ) (x y : addSubmonoidInProof) (hx : x ∈ submoduleInProof J K) (hy : y ∈ submoduleInProof J K') :
    x * y ∈ submoduleInProof J (K + K') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [submoduleInProof, submoduleInProof, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro z ⟨x', ⟨a, b, ⟨ha1Impl, ha2Impl⟩, rfl⟩, y', ⟨a', b', ⟨hb1, hb2⟩, rfl⟩, rfl⟩
  refine ⟨a + a', b + b', ⟨fun i hi => ?_, fun i => ?_⟩, (singleEqPow a b a' b').symm⟩
  · simp [(ha1Impl i hi).1, (ha1Impl i hi).2, (hb1 i hi).1, (hb1 i hi).2]
  · have := ha2Impl i
    have := hb2 i
    simp only [Pi.add_apply]
    omega

theorem addSubmonoidMemSubmodule (J : Finset (Fin 4)) : (1 : addSubmonoidInProof) ∈ submoduleInProof J 0 := by
  rw [← oneIdentity_49]
  exact aevalMemDegree ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem mvPolynomialMemSubmodule_4 (J : Finset (Fin 4)) (K : ℕ) (c : ℂ) : MvPolynomial.C c ∈ submoduleInProof J K := by
  have : MvPolynomial.C c = c • (1 : addSubmonoidInProof) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (monotoneSubmodule_4 J (Nat.zero_le K) (addSubmonoidMemSubmodule J))

theorem submoduleMembership_112 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : nodeInProof i ∈ submoduleInProof J 2 := by
  have := singleEqPow_3 i 1 0
  rw [pow_one, pow_zero, mul_one] at this
  rw [← this]
  refine aevalMemDegree ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem submoduleMembership_94 (J : Finset (Fin 4)) (i : Fin 4) (hi : i ∈ J) : eisensteinSeriesUpperHalfPlane i ∈ submoduleInProof J 3 := by
  have := singleEqPow_3 i 0 1
  rw [pow_one, pow_zero, one_mul] at this
  rw [← this]
  refine aevalMemDegree ⟨fun j hj => ?_, fun j => ?_⟩
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [this]
  · by_cases h : j = i
    · subst h; simp
    · simp [h]

theorem powMemSubmodule_14 (J : Finset (Fin 4)) (K : ℕ) (x : addSubmonoidInProof) (hx : x ∈ submoduleInProof J K) :
    ∀ n : ℕ, x ^ n ∈ submoduleInProof J (K * n)
  | 0 => by simpa using addSubmonoidMemSubmodule J
  | n + 1 => by
    rw [pow_succ, show K * (n + 1) = K * n + K by ring]
    exact mulMemSubmodule_7 J _ _ _ _ (powMemSubmodule_14 J K x hx n) hx

theorem prodMemSubmodule_5 {α : Type} [DecidableEq α] (J : Finset (Fin 4)) (K : ℕ) (s : Finset α)
    (f : α → addSubmonoidInProof) (hf : ∀ j ∈ s, f j ∈ submoduleInProof J K) : ∏ j ∈ s, f j ∈ submoduleInProof J (K * s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using addSubmonoidMemSubmodule J
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
      show K * (s.card + 1) = K + K * s.card by ring]
    exact mulMemSubmodule_7 J _ _ _ _ (hf x (Finset.mem_insert_self x s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem castAddMembership (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.castAdd 4 i ∈ castAddNatAdd J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'
  · have := congrArg Fin.val h1
    simp at this
    omega

theorem natAddMembership (J : Finset (Fin 4)) (i : Fin 4) (h : Fin.natAdd 4 i ∈ castAddNatAdd J) : i ∈ J := by
  obtain ⟨i', hi', h1 | h1⟩ := h
  · have := congrArg Fin.val h1
    simp at this
    omega
  · have : i = i' := by
      have := congrArg Fin.val h1
      simp at this
      exact Fin.ext this
    exact this ▸ hi'

theorem mvPolynomialEqCastAdd (v : Fin 8 →₀ ℕ) :
    MvPolynomial.monomial v (1 : ℂ) =
      optionEquivLeftEqZero (fun i => v (Fin.castAdd 4 i)) (fun i => v (Fin.natAdd 4 i)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  show ∏ i : Fin (4 + 4), MvPolynomial.X i ^ v i = _
  rw [Fin.prod_univ_add, optionEquivLeftEqZero, Finset.prod_mul_distrib]
  rfl

theorem bMemSubmodule_3 (J : Finset (Fin 4)) (d : ℕ) (b : addSubmonoidInProof)
    (hb : b ∈ MvPolynomial.supported ℂ (castAddNatAdd J)) (hd : b.totalDegree ≤ d) : b ∈ submoduleInProof J (3 * d) := by
  rw [MvPolynomial.as_sum b]
  refine Submodule.sum_mem _ fun v hvImpl => ?_
  rw [show MvPolynomial.monomial v (b.coeff v) =
      b.coeff v • MvPolynomial.monomial v (1 : ℂ) by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
  refine Submodule.smul_mem _ _ ?_
  rw [mvPolynomialEqCastAdd]
  have hVarsSubsetUniv : ∀ k, v k ≠ 0 → k ∈ castAddNatAdd J := by
    intro k hk
    have : k ∈ b.vars := MvPolynomial.mem_vars k |>.mpr ⟨v, hvImpl, by simpa using hk⟩
    exact MvPolynomial.mem_supported.mp hb (by simpa using this)
  have hsum : ∀ i, v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ d := by
    intro i
    have h1 := MvPolynomial.le_totalDegree hvImpl
    rw [Finsupp.sum_fintype _ _ (by simp)] at h1
    have hNeInProof : Fin.castAdd 4 i ≠ Fin.natAdd 4 i := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have h2 : v (Fin.castAdd 4 i) + v (Fin.natAdd 4 i) ≤ ∑ k, v k := by
      rw [← Finset.sum_pair hNeInProof]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  refine aevalMemDegree ⟨fun i hi => ⟨?_, ?_⟩, fun i => ?_⟩
  · by_contra h
    exact hi (castAddMembership J i (hVarsSubsetUniv _ h))
  · by_contra h
    exact hi (natAddMembership J i (hVarsSubsetUniv _ h))
  · have := hsum i
    simp only
    omega

end

end IsogenyEstimates.TranscendenceMethod.MvPowerSeriesMaxSynthPendingDepthTheory
