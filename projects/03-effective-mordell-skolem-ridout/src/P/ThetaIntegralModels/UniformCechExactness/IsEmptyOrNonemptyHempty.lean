module
public import P.ThetaIntegralModels.UniformCechExactness.LinearOrderIsEmptyCondition
public import P.ThetaIntegralModels.UniformCechExactness.BaseChangeSubLe

@[expose] public section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData

theorem hflatHchart (expInProof_151 : LinearOrderCardCondition_2.{u})
    (hchart : IdealMvPolynomialCondition_46.{u}) (hflatImpl : LinearOrderCardCondition_6.{u}) :
    LinearOrderIdealCondition_6.{u} := by
  intro ι B _ _ _ _ C 𝔞 d₀ htwImpl himgImpl hex hloc
  obtain ⟨n₀, hn₀⟩ := expInProof_151 ι B C d₀ hex
  exact ⟨n₀, fun d hd => hflatImpl ι B C d (fun n hn => hn₀ d hd n hn)
    (fun J hJImpl => hchart ι B C 𝔞 htwImpl himgImpl hloc J hJImpl d)⟩

theorem cardEqCardLeUniv {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (q : ℕ) (m : ℤ) (hq : Fintype.card ι < q) :
    C.RankFilterCardCondition 0 q m := by
  intro c e hc _ _ _
  have hc0 : c = 0 := by
    funext J
    by_contra hJImpl
    have := hc.card_eq J hJImpl
    have := J.card_le_univ
    omega
  refine ⟨0, 0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
    fun J l a ha => by simp at ha, ?_⟩
  funext J
  simp [hc0, filterCard_2, rankInProof_2]

theorem isEmptyOrNonemptyHempty (huni : LinearOrderCardCondition_3.{0})
    (evalPderiv_4 : LinearOrderIdealCondition_6.{0}) (hpres : IsNoetherianRingIdealCondition_2.{0})
    (hexact : FlatSubmoduleIdentityCondition.{0}) (hbc : IdealMvPolynomialCondition_54.{0})
    (hvan : LinearOrderIdealCondition_4.{0}) (transcendentalAlgebraMap_9 : LinearOrderIdealCondition_5.{0})
    (hempty : LinearOrderIsEmptyCondition.{0}) : IsNoetherianRingLinearOrderCondition := by
  intro B ι _ _ _ _ 𝔞 hhom hloc
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, fun B' ν _ _ q m hm => hempty ι B B' ν 𝔞 q m hm⟩
  obtain ⟨C, hrank, htwImpl, himgImpl, hex⟩ := hpres ι B 𝔞 hhom
  obtain ⟨n₁, hn₁⟩ := evalPderiv_4 ι B C 𝔞 0 htwImpl himgImpl (fun j _ => hex j 0) hloc
  obtain ⟨n₀, hn₀⟩ := huni ι B C
  refine ⟨n₀.toNat, fun B' ν _ _ q m hm => ?_⟩
  apply transcendentalAlgebraMap_9 ι B B' ν 𝔞 q m
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι → (C.baseChangeImpl (algebraMap B B')).IteratedPreimageDiffCondition j n₁ :=
    fun j hj => hexact ι B B' C n₁ (Fintype.card ι) (fun j' _ => hex j' n₁) hn₁ j (by omega)
  have hBaseChangeEqBy : (C.baseChangeImpl (algebraMap B B')).RankFilterCardCondition 0 q m := by
    rcases le_or_gt q (Fintype.card ι) with hq | hq
    · exact hn₀ B' (algebraMap B B') n₁ hex' m (by omega) q hq
    · exact cardEqCardLeUniv _ q m hq
  exact hvan ι B' (C.baseChangeImpl (algebraMap B B')) (𝔞.map (MvPolynomial.map (algebraMap B B')))
    hrank htwImpl (hbc ι B B' (algebraMap B B') C 𝔞 himgImpl) q m hBaseChangeEqBy

end Arithmetic.AbelianHeights.UniformCechExactness
