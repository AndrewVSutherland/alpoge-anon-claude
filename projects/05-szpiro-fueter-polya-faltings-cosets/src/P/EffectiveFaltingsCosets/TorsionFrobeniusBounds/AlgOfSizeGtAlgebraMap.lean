module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition

private theorem algOfSizeGtElim {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : Exceptional m fun _ : Unit => e) (y : τ → L) : AlgOfSize m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem algOfSizeGtAlgebraMap_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hRS : PolynomialCardCondition G) {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.CharZeroPointLamGData g θ P o ξ C) {s : S.G.Point S.E} {spanUniv_3 : Fin (S.r + 1) → S.E}
    (hs : s.SrcCompatAevalIffTgtData spanUniv_3) (hysImpl : ∀ l, Exceptional (G^[4] g) fun _ : Unit => spanUniv_3 l) {finiteIndexInProof_14 : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).SrcCompatAevalIffTgtData x) (hxo : x finiteIndexInProof_14 = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : NatDegreeBoundedDegreeCondition (G^[2] g) R)
    (hR0Impl : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    AlgOfSize (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have logHeightLeNum : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have hvImpl : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.powLeSize hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.bLePow i g
  have insertInProof_7 := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.existsAevalConditionAlgOfSize_4 logHeightLeNum (hg 4) hS hvImpl Γ.hasImpl insertInProof_7
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using algOfSizeGtElim (L := Ω) (hysImpl l) v
  obtain ⟨c, hc, hxw⟩ := hw.existsAlgebraMapRange hx
  have hw0 : w finiteIndexInProof_14 ≠ 0 := by
    intro h0
    have := congrFun hxw finiteIndexInProof_14
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w finiteIndexInProof_14 := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw finiteIndexInProof_14
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have hPowEqAddMem : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, AlgOfSize (G^[6] g) v (x l) := by
    intro l
    have := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 logHeightLeNum hvImpl w hws (a := X l) (b := X finiteIndexInProof_14) ((boundedDegreeMvPolynomial l).mono hPowEqAddMem)
      ((boundedDegreeMvPolynomial finiteIndexInProof_14).mono hPowEqAddMem) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, AlgOfSize (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := UltrafilterTendstoTendstoCharZero.algOfSizeAeval_2 logHeightLeNum hvImpl x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (boundedDegreeMvPolynomial_2 _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : FieldCharZeroCharZeroQuotData := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := hvImpl }
  have hCardEqFinrank : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have hMapInjectiveDistinct : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply hR0Impl
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : AlgOfSize (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z hCardEqFinrank hMapInjectiveDistinct
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, AlgOfSize (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial _)).mono h2
  have hDepPos_3 := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(hCardEqFinrank.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact Exceptional.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) hDepPos_3

end GCondition

end Corollaries.LogCotangent
