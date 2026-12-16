module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2

public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open RankTwistDiffVertexData

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem aMemCoeff {f g : addMonoidAlgebra_2 ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem CardEqCardRenamingZIdentityVertex.intermediateFieldGt {n : ℕ} {c d : Finset ι → κ → addMonoidAlgebra_2 ι B}
    (hc : CardEqCardRenamingZIdentityVertex n c) (hd : CardEqCardRenamingZIdentityVertex n d) : CardEqCardRenamingZIdentityVertex n (c - d) where
  card_eq J hJImpl := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have hd0Impl : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact hJImpl (by simp [hc0, hd0Impl])
  renamingZIdentity J l a ha :=
    (aMemCoeff ha).elim (hc.renamingZIdentity J l a) (hd.renamingZIdentity J l a)

private theorem VertexCondition.intermediateFieldGt [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → addMonoidAlgebra_2 ι B} (hc : VertexCondition μ c)
    (hd : VertexCondition μ d) : VertexCondition μ (c - d) := fun J l a ha =>
  (aMemCoeff ha).elim (hc J l a) (hd J l a)

private theorem subIdentity_319 [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    filterCard_2 (c - d) = filterCard_2 c - filterCard_2 d := by
  funext J
  simp [filterCard_2, smul_sub, Finset.sum_sub_distrib]

theorem hdiffHcomm : ArithmeticAbelianHeightsCondition_414.{u} := by
  intro hdd hdiff hact hcomm hlift hloc hexact ι B _ _ _ _ C q n m d₀ hn hex hstepImpl c e hc hch he
    hce
  obtain ⟨e₁, he₁, hAddEqBy_46, hHlift_16⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.rankInProof q m) c).2 hch)
  have hHdiffIdentity_2 := hdiff ι B _ (n + 1) (C.rankInProof (q + 1) m) e₁
  obtain ⟨u, hu, hUpperRightHomIdentity, maxInProof_112⟩ : ∃ u, CardEqCardRenamingZIdentityVertex (n + 2) u ∧
      VertexCondition (C.rankInProof (q + 2) m) u ∧ C.rankInProof_2 (q + 1) u = filterCard_2 e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (hHdiffIdentity_2.1 he₁) (hHdiffIdentity_2.2 hAddEqBy_46) ?_
      rw [(hcomm ι B C q).1, hHlift_16, ← hce, hdd]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra hJImpl
      have := (hHdiffIdentity_2.1 he₁).card_eq J (Ne.symm (by simpa [rankInProof_2] using hJImpl))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', hHbHstep, -, -, hHbHstep_2⟩ := hstepImpl e₁ u he₁ hAddEqBy_46 hu maxInProof_112.symm
  have hRedIdentity_4 : filterCard_2 (c - C.rankInProof_2 q b') = 0 := by
    rw [subIdentity_319, ← (hcomm ι B C q).1, hce, ← hHlift_16, hHbHstep_2, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, tendstoInProof_16, hbc⟩ := hexact ι B _ n (C.rankInProof q m) _
    (hc.intermediateFieldGt ((hact ι B C q n m b').1 hb')) (hch.intermediateFieldGt ((hact ι B C q n m b').2 hHbHstep)) hRedIdentity_4
    (fun h => by omega)
  exact ⟨b, b', hb, tendstoInProof_16, hb', hHbHstep, by rw [hbc, sub_add_cancel]⟩

end Arithmetic.AbelianHeights.UniformCechExactness
