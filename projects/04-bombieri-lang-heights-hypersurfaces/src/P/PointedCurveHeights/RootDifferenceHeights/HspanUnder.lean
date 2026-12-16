module
public import P.PointedCurveHeights.RootDifferenceHeights.ArithmeticAbelianHeightsCondition

public section

namespace Arithmetic.AbelianHeights

open NumberField

private theorem sMemPow {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have hPmax : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, hIsDedekindDomainIff⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, hLogLePow_11, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, hQne⟩ := (hIsDedekindDomainIff Q).mp hLogLePow_11
      have : Q.IsPrime := hQ.1
      have hAevalGtElim : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 hAevalGtElim
      exact hQne (hQmax.eq_of_le hPmax.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (hPmax.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have hNumEqBy : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hNumEqBy
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have hz1Impl : z - 1 = -y := by rw [← hyz]; ring
    rw [hz1Impl]
    exact neg_mem hy
  · intro Q hQ hAevalEqZero_2 hQP
    have hLogLePow_11 : Q ∈ T := (hIsDedekindDomainIff Q).mpr ⟨⟨hQ, ⟨hAevalEqZero_2.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hLogLePow_11)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem hspanUnder : ArithmeticAbelianHeightsCondition_145 := by
  intro argumentInProof_38 hTypeInProof_11 underInProof_3 fibInProof F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, hspanImpl⟩ := fibInProof F L P hP j m hm hm1
  obtain ⟨s, hsIImpl, hs1, hSMemQ⟩ := sMemPow (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := argumentInProof_38 F L P m s hs1 hSMemQ
  have hMulIdentity_119 : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply underInProof_3 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have algebraMapInProof_149 : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := hTypeInProof_11 F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [hspanImpl, mul_comm s x]
    exact Ideal.mul_mem_mul hx hsIImpl)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have htwImpl : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact algebraMapInProof_149 (by simpa using sub_mem htwImpl hMulIdentity_119)

end Arithmetic.AbelianHeights
