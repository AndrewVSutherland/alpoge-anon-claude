import P.ArithmeticMiyaokaYau.FunctionDegrees.MatrixIdentity
import P.ArithmeticMiyaokaYau.FunctionDegrees.ToNatLeMul

namespace Arithmetic.EffectiveFormImpl
open FunctionFieldCurves IntermediateField LeDefFinrankSupAddFinrankInfEqTheory

theorem topUnfold : InlConditionCondition_2 := by
  intro L hP hdInProof _ C n hC
  have hPl := hP ℂ C.K
  obtain ⟨G, hG, differentiableAtInProof_33, hG0Impl⟩ := hC
  obtain ⟨hz, -, ⟨j, hj⟩⟩ := hdInProof ℂ C.K C.z G n C.top hG differentiableAtInProof_33 hG0Impl
  refine ⟨fun D y => ?_, fun f D hD => ?_⟩
  · unfold FieldAlgTopParData.analyticAtIdentity
    rw [div_eq_mul_inv]
    have h1 := hPl.mul (MvPolynomial.aeval C.z (mNePolynomial D fun m => y (true, m)))
      (MvPolynomial.aeval C.z (mNePolynomial D fun m => y (false, m)))⁻¹
    rw [hPl.inv] at h1
    have h2 := toNatLeMul L hP C.z n hz D (fun m => y (true, m))
    have h3 := toNatLeMul L hP C.z n hz D (fun m => y (false, m))
    have : 4 * D * n = 2 * D * n + 2 * D * n := by ring
    omega
  · have hr : Set.range C.z = {C.z 0, C.z 1} := by
      ext a; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩
    have hTopIdentity_8 : adjoin ℂ ({C.z 0, C.z 1} : Set C.K) = ⊤ := hr ▸ C.top
    have hAdjoinEqPairComm : adjoin ℂ ({C.z 1, C.z 0} : Set C.K) = ⊤ := by
      rw [Set.pair_comm]; exact hTopIdentity_8
    have hnDImpl : n + 1 ≤ D := by nlinarith
    fin_cases j
    · replace hj : ∀ c : ℂ, C.z 0 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 0⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 0
      obtain ⟨c, c', -, hfeq⟩ := matrixIdentity_3 L hP hj hTopIdentity_8 n hN (hz 1) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K),
          ((p.1 : ℕ), (p.2 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨p.1.2, by have := p.2.2; omega⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 0⟯ C.K) =>
          ((p.1 : ℕ), (p.2 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      obtain ⟨dimForAllData, hynImpl⟩ := mvPolynomialEqSum_5 C.z D _ c _ hinj hR _ (fun p => rfl)
      obtain ⟨hMvPolynomial_36, distInProof_13⟩ := mvPolynomialEqSum_5 C.z D _ c' _ hinj hR _ (fun p => rfl)
      refine ⟨fun b => cond b.1 (dimForAllData b.2) (hMvPolynomial_36 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (mNePolynomial D dimForAllData) / MvPolynomial.aeval C.z (mNePolynomial D hMvPolynomial_36)
      rw [hynImpl, distInProof_13]; exact hfeq
    · replace hj : ∀ c : ℂ, C.z 1 ≠ algebraMap ℂ C.K c := hj
      have hN : Module.finrank ℂ⟮C.z 1⟯ C.K ≤ n := by rw [← (hPl.rank _ hj).1]; exact hz 1
      obtain ⟨c, c', -, hfeq⟩ := matrixIdentity_3 L hP hj hAdjoinEqPairComm n hN (hz 0) f D hD
      have hR : ∀ p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K),
          ((p.2 : ℕ), (p.1 : ℕ)) ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1) := by
        intro p
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by have := p.2.2; omega, p.1.2⟩
      have hinj : Function.Injective fun p : Fin (D + 1) × Fin (Module.finrank ℂ⟮C.z 1⟯ C.K) =>
          ((p.2 : ℕ), (p.1 : ℕ)) := by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.2) (Fin.ext h.1)
      obtain ⟨dimForAllData, hynImpl⟩ := mvPolynomialEqSum_5 C.z D _ c _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      obtain ⟨hMvPolynomial_36, distInProof_13⟩ := mvPolynomialEqSum_5 C.z D _ c' _ hinj hR
        (fun p => C.z 1 ^ (p.1 : ℕ) * C.z 0 ^ (p.2 : ℕ)) (fun p => mul_comm _ _)
      refine ⟨fun b => cond b.1 (dimForAllData b.2) (hMvPolynomial_36 b.2), ?_⟩
      change f = MvPolynomial.aeval C.z (mNePolynomial D dimForAllData) / MvPolynomial.aeval C.z (mNePolynomial D hMvPolynomial_36)
      rw [hynImpl, distInProof_13]; exact hfeq

end Arithmetic.EffectiveFormImpl
