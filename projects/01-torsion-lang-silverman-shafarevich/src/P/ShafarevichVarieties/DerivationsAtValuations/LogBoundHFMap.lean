import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.DerivationsAtValuations.IdealNormEqProdEmbeddings

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem logBoundHFMap : CramerGeneratesSolutionsGlobalData → ValuationSubringCondition_9 → ValuationSubringIdealCondition_4 → NumberFieldFinrankCondition_124 → NumberFieldFinrankCondition_16 := by
  intro o existsNumberFieldFinrank qs logBound_4 s N n d a b r b0Impl
  obtain ⟨c, hc⟩ := logBound_4 s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.globalInProof s N n d a b K F).1 hF).1 g
  obtain ⟨D, D0Impl, hD, finrankEqProd⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NormEqProdEmbeddingsPowLeOneIffOfTheory.idealEqLog hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, NormEqProdEmbeddingsPowLeOneIffOfTheory.size H1 hD hm, fun O hO => ?_⟩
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

end ProjectiveVarieties
