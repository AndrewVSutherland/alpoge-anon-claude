import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.DerivationsAtValuations.IdealNormEqProdEmbeddings

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties.E

theorem elimIdentityComputableMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ValuationSubringCondition_9 → ValuationSubringIdealCondition_4 → CoeffFinrankCondition_3 → AevalCoeffCondition_2 := by
  rintro o elimIdentity_3 existsNumberFieldFinrank qs ⟨G, cG, hc⟩
  refine ⟨fun σ => G σ + (σ + 1) * (σ + 1) + 2, ((elimIdentity_3.searchInProof _ _).2 ((elimIdentity_3.searchInProof _ _).2 cG ((elimIdentity_3.searchInProof _ _).2 Computable.succ Computable.succ).2.1).1 (Computable.const 2)).1, ?_⟩
  intro σ s N n d a b K _ _ F hσ a0 hF b0Impl M g H H1 fa hH
  obtain ⟨hF', e⟩ := ((o.globalInProof s N n d a b K F).1 hF).1 g
  obtain ⟨D, D0Impl, hD, finrankEqProd⟩ := hc σ s N n d a b K _ hσ a0 hF' H H1 hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NormEqProdEmbeddingsPowLeOneIffOfTheory.idealEqLog hα (hH α).1 H1 (hH α).2 le_rfl
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, ?_, fun O hO => ?_⟩
  · have B := fun c c' k => elimIdentity_3.searchInProof_2 c c' _ (Module.finrank ℚ K) k H H (Module.finrank_pos (R := ℚ) (M := K)) H1
    have H0 := zero_le_one.trans H1
    have l1 := (pow_le_pow_left₀ D.cast_nonneg hD (a * (n + 1) + b + 1)).trans (B _ 0 _).2.2.2.2.1
    have l2Impl := hm.trans ((pow_le_pow_left₀ H0 (B 0 0 0).1 _).trans (B 0 0 0).2.2.2.2.2.1)
    have n1 : a * (n + 1) ≤ σ * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have n2Impl : (σ + 1) * (σ + 1) = σ * (σ + 1) + (σ + 1) := Nat.succ_mul _ _
    have toNNRealSubmodule : G σ + (a * (n + 1) + b + 1) + (0 + 1) + 1 ≤ G σ + (σ + 1) * (σ + 1) + 2 := by omega
    rw [Nat.cast_mul, Nat.cast_pow]
    exact ((mul_le_mul l1 l2Impl m.cast_nonneg (H0.trans (B _ 0 0).1)).trans (B _ _ 0).2.2.2.1).trans ((B _ _ 0).2.2.1 toNNRealSubmodule le_rfl le_rfl)
  replace fa := fa O hO
  have minpolyIdentity := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, colLeSpan, (o.sat N K _).2.1] at minpolyIdentity
  obtain ⟨t, ht⟩ := qs N n d a b K O D (colLeSpan d F) g b0Impl (natCast_mem O D) minpolyIdentity (existsNumberFieldFinrank s N n d a b K O F fa) (e ▸ finrankEqProd O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.aevalInProof s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.aevalInProof s N K F).2.2.2.1 d hF.valueEqZero_17).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := NormEqProdEmbeddingsPowLeOneIffOfTheory.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (NormEqProdEmbeddingsPowLeOneIffOfTheory.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.aevalInProof s N K (aevalInProof g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => NormEqProdEmbeddingsPowLeOneIffOfTheory.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.aevalInProof s N K _).2.2.2.1 d hF'.valueEqZero_17).2.1, (o.aevalInProof s N K F).2.1, g.mul_inv, (o.aevalInProof s N K F).1, coeff_C_mul] at h3
  have h4 := NormEqProdEmbeddingsPowLeOneIffOfTheory.pNeNatDegree O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end ProjectiveVarieties.E
