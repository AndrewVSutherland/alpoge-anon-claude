import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem twistRepIdentity : RulesConditionUniformCondition := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have aevalEqZero := k.meanInProof hb
  obtain ⟨a, ha0, ha⟩ := aevalEqZero.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => if logLeNatAbs (b.1 a) = 0 then (0 : ℝ) else 1 :=
    aevalEqZero.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (aevalEqZero.product a ha0).1 hφ
  set χ : FieldPointAbsoluteValueStrictData L t → ℝ := fun b => if logLeNatAbs (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ eNNRealLeBall χ := aevalEqZero.vInProof.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (eNNRealLeBall χ + 1) := by positivity
  have hs : SubmoduleColIdentityCondition ((ε / (eNNRealLeBall χ + 1)) • χ) := aevalEqZero.map₂ (fun u _ => (ε / (eNNRealLeBall χ + 1)) * u) _ _ (by simp) hi hi
  have hy : SubmoduleColIdentityCondition (φ + (ε / (eNNRealLeBall χ + 1)) • χ) := aevalEqZero.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (eNNRealLeBall χ + 1)) • χ with distInProof_13
  have good : ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, ValuationCondition L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [distInProof_13, hχ, h0, h, valueEqZero_15] using hc)
  have all : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, ValuationCondition L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : logLeNatAbs (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((iffUnfoldNegLeNegIff one_ne_zero h0).1 (by rw [valueEqZero_15, e]))
        ((iffUnfoldNegLeNegIff h0 one_ne_zero).1 (by rw [valueEqZero_15, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [distInProof_13, hχ, h', dimInProof] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := aevalEqZero.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [distInProof_13, aevalEqZero.vInProof.add _ _ hφ hs, aevalEqZero.vInProof.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := aevalEqZero.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.MatrixAlgCondition (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', subInProof_60, p3Impl, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', subInProof_60, e ▸ p2 z _ h2, p3Impl⟩

end Arithmetic.Parshin.CanonicalClassInequality
