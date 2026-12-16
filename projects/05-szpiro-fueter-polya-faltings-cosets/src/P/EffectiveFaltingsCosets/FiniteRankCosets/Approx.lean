module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.FiniteRankCosets.ValuationLeMul
public import P.EffectiveFaltingsCosets.FiniteRankCosets.EtaleCoordinates

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.LiftCondition_5
open MvPolynomial

theorem valuationLeOne_52 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem valuationBound_122 {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem valuationBound_60 {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem valuationIdentity_21 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (hpvImpl : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (valuationLeOne_52 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hpvImpl
  simp at this

theorem evalIdentity_498 {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure ValuationSubringEtaleCoordinatesMv (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E) extends EtaleCoordinates S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.Point S.E)
  G₀ : AddSubgroup (S.G.Point S.E)
  n_ne_zero : n ≠ 0
  hEvalIdentity : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.SrcCompatAevalIffTgtData x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.Point S.E,
    p'.SrcCompatAevalIffTgtData (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).SrcCompatAevalIffTgtData y → y o = 1 →
      eval y (f o) ≠ 0 → p'.SrcCompatAevalIffTgtData fun l => eval y (f l)

namespace ValuationSubringEtaleCoordinatesMv
variable {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E} (R : ValuationSubringEtaleCoordinatesMv S O)

def existsDifferentiableOnMetric (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (valuationLeMul_4 O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem detIdentityMembership_3 (l i : Fin (S.r + 1)) : R.existsDifferentiableOnMetric l i ∈ O :=
  (valuationLeMul_4 O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def natDegreeNeEval (l i : Fin (S.r + 1)) : S.E := R.existsDifferentiableOnMetric l i - R.e l * R.existsDifferentiableOnMetric R.o i

theorem addMemLifts (l i : Fin (S.r + 1)) : R.natDegreeNeEval l i ∈ O :=
  sub_mem (R.detIdentityMembership_3 l i) (mul_mem (R.integral l) (R.detIdentityMembership_3 R.o i))

def maxLeRange (X : S.G.Point S.E) : S.G.Point S.E :=
  open Classical in
  if h : ∃ Y : S.G.Point S.E, Y.SrcCompatAevalIffTgtData fun l => eval (R.imLmEqReLm X) (R.f l) then h.choose else 0

def completionIdentity (X : S.G.Point S.E) : O.ValueGroup := R.size (R.maxLeRange X)

theorem approx {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.imLmEqReLm X) (R.f l) - R.e l - ∑ i, R.existsDifferentiableOnMetric l i * (R.imLmEqReLm X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (valuationLeMul_4 O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.imLmEqReLm X - R.e) hX.sizeLtOne.le ((R.sizeIffValuation _ _).1 le_rfl)
  simpa [existsDifferentiableOnMetric, R.hEvalIdentity] using h

theorem valuationLeSize_3 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.imLmEqReLm X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.sizeLtOne.le)
  have h2 := valuationBound_122 O (R.detIdentityMembership_3 l) ((R.sizeIffValuation X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem valuationLeSize_4 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) :
    O.valuation (eval (R.imLmEqReLm X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.mvPolynomialInProof_35.2.1] using R.valuationLeSize_3 hX R.o

theorem valuationEqOne_195 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) :
    O.valuation (eval (R.imLmEqReLm X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.valuationLeSize_4 hX) hX.sizeLtOne
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem evalNeZero_73 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) : eval (R.imLmEqReLm X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.valuationEqOne_195 hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem yIdentity_77 {X Y : S.G.Point S.E} (hY : Y.SrcCompatAevalIffTgtData fun l => eval (R.imLmEqReLm X) (R.f l)) : R.maxLeRange X = Y := by
  have h : ∃ Y : S.G.Point S.E, Y.SrcCompatAevalIffTgtData fun l => eval (R.imLmEqReLm X) (R.f l) := ⟨Y, hY⟩
  rw [maxLeRange, dif_pos h]
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext h.choose_spec hY

theorem evalMembership_7 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) :
    (R.maxLeRange X).SrcCompatAevalIffTgtData (fun l => eval (R.imLmEqReLm X) (R.f l)) ∧ R.maxLeRange X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.hasImpl.1 hX.hasImpl.2 (R.evalNeZero_73 hX)
  rw [R.yIdentity_77 hp']
  exact ⟨hp', hsub⟩

theorem indicatorIdentity_9 {X X' : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (hX' : R.MatrixDerivationCondition X')
    (hs : X' - X ∈ R.S₀) : R.maxLeRange X' = R.maxLeRange X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.hasImpl.1 hX.hasImpl.2 (R.evalNeZero_73 hX)
  have h := hinv (X' - X) hs (R.imLmEqReLm X') (by simpa using hX'.hasImpl.1) hX'.hasImpl.2 (R.evalNeZero_73 hX')
  rw [R.yIdentity_77 hp', R.yIdentity_77 h]

theorem evalIdentity_309 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) :
    (R.maxLeRange X).SrcCompatAevalIffTgtData (R.imLmEqReLm (R.maxLeRange X)) ∧ R.imLmEqReLm (R.maxLeRange X) R.o = 1 ∧
      R.imLmEqReLm (R.maxLeRange X) = fun l => (eval (R.imLmEqReLm X) (R.f R.o))⁻¹ * eval (R.imLmEqReLm X) (R.f l) := by
  have hNeInProof := R.evalNeZero_73 hX
  have hh := (R.evalMembership_7 hX hG).1.smul (inv_ne_zero hNeInProof)
  have ho : ((eval (R.imLmEqReLm X) (R.f R.o))⁻¹ • fun l => eval (R.imLmEqReLm X) (R.f l)) R.o = 1 := by
    simp [hNeInProof]
  have hc := R.yIdentity_19 hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem valuationLeSize_2 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.imLmEqReLm (R.maxLeRange X) l - R.e l - ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm X i - R.e i)) ≤
      R.size X * R.size X := by
  have hNeInProof := R.evalNeZero_73 hX
  have hvo := R.valuationEqOne_195 hX
  set γ := R.size X
  set arrGt := eval (R.imLmEqReLm X) (R.f R.o)
  set dualNumber := eval (R.imLmEqReLm X) (R.f l)
  set al := ∑ i, R.existsDifferentiableOnMetric l i * (R.imLmEqReLm X i - R.e i)
  set maximalSubsetQ := ∑ i, R.existsDifferentiableOnMetric R.o i * (R.imLmEqReLm X i - R.e i)
  have hγ : γ ≤ 1 := hX.sizeLtOne.le
  have hMulEqMulLeOfLeOneLeft : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have hrlImpl : O.valuation (dualNumber - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (arrGt - 1 - maximalSubsetQ) ≤ γ * γ := by simpa [R.mvPolynomialInProof_35.2.1] using R.approx hX R.o
  have halImpl : O.valuation al ≤ γ := valuationBound_122 O (R.detIdentityMembership_3 l) ((R.sizeIffValuation X _).1 le_rfl)
  have hao : O.valuation maximalSubsetQ ≤ γ := valuationBound_122 O (R.detIdentityMembership_3 R.o) ((R.sizeIffValuation X _).1 le_rfl)
  have hValuationIdentity_49 : O.valuation (arrGt - 1) ≤ γ := R.valuationLeSize_4 hX
  have hsum : ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm X i - R.e i) = al - R.e l * maximalSubsetQ := by
    show ∑ i, (R.existsDifferentiableOnMetric l i - R.e l * R.existsDifferentiableOnMetric R.o i) * (R.imLmEqReLm X i - R.e i) =
      ∑ i, R.existsDifferentiableOnMetric l i * (R.imLmEqReLm X i - R.e i) - R.e l * ∑ i, R.existsDifferentiableOnMetric R.o i * (R.imLmEqReLm X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.imLmEqReLm (R.maxLeRange X) l - R.e l - ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm X i - R.e i) =
      arrGt⁻¹ * ((dualNumber - R.e l - al) - R.e l * (arrGt - 1 - maximalSubsetQ) - (al - R.e l * maximalSubsetQ) * (arrGt - 1)) := by
    rw [hsum, (R.evalIdentity_309 hX hG).2.2]
    have hinv : arrGt⁻¹ * arrGt = 1 := inv_mul_cancel₀ hNeInProof
    dsimp only
    linear_combination (R.e l + al - R.e l * maximalSubsetQ) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le hrlImpl (valuationBound_60 O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le halImpl (valuationBound_60 O (R.integral l) hao)) hValuationIdentity_49

theorem sizeBound_20 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) :
    R.MatrixDerivationCondition (R.maxLeRange X) ∧ R.size (R.maxLeRange X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.imLmEqReLm (R.maxLeRange X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.valuationLeSize_2 hX hG l) (mul_le_of_le_one_left' hX.sizeLtOne.le)
    have h2 := valuationBound_122 O (R.addMemLifts l) ((R.sizeIffValuation X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.evalIdentity_309 hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.sizeLtOne⟩, (R.sizeIffValuation _ _).2 hle⟩

theorem evalMembershipAddMemMem {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) : R.maxLeRange X ∈ R.G₀ := by
  have h := R.le (R.evalMembership_7 hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem valueEqZero_502 : R.maxLeRange 0 = 0 := by
  apply R.yIdentity_77
  rw [EtaleCoordinates.yIdentityEq]
  simpa [R.hEvalIdentity] using R.pointInProof_5

theorem completionIdentityEqZero_4 : R.completionIdentity 0 = 0 := by
  rw [completionIdentity, valueEqZero_502, EtaleCoordinates.sizeEqZero]

theorem completionIdentityLeSize {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) : R.completionIdentity X ≤ R.size X :=
  (R.sizeBound_20 hX hG).2

theorem arithmeticActionIdentity_146 (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.Point S.E} {y} (hY : Y.SrcCompatAevalIffTgtData y) (hy : y R.o = 1) :
    R.imLmEqReLm (S.arithmeticActionImpl τ Y) = fun l => τ (y l) :=
  R.yIdentity_19 (S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem arithmeticActionIdentity_172 (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.Point S.E}
    (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (hs : S.arithmeticActionImpl τ X - X ∈ R.S₀) : S.arithmeticActionImpl τ (R.maxLeRange X) = R.maxLeRange X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.hasImpl.1 hX.hasImpl.2 (R.evalNeZero_73 hX)
  have inlInProof_57 : (S.arithmeticActionImpl τ X).SrcCompatAevalIffTgtData fun l => τ (R.imLmEqReLm X l) :=
    S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.hasImpl.1
  have hXMembership_2 : (X + (S.arithmeticActionImpl τ X - X)).SrcCompatAevalIffTgtData fun l => τ (R.imLmEqReLm X l) := by
    simpa using inlInProof_57
  have ho : (fun l => τ (R.imLmEqReLm X l)) R.o = 1 := by simp [hX.hasImpl.2]
  have hfo : eval (fun l => τ (R.imLmEqReLm X l)) (R.f R.o) ≠ 0 := by
    rw [evalIdentity_498 τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.evalNeZero_73 hX)
  have h := hinv _ hs _ hXMembership_2 ho hfo
  simp only [evalIdentity_498 τ _ (hτ _)] at h
  rw [R.yIdentity_77 hp']
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem distLeR (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.arithmeticActionImpl τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.completionIdentity X := by
  obtain ⟨l, hl⟩ := R.sizeEqValuation (R.maxLeRange X)
  have hc := R.evalIdentity_309 hX hG
  refine ⟨R.imLmEqReLm (R.maxLeRange X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.arithmeticActionIdentity_146 τ hc.1 hc.2.1
  rw [R.arithmeticActionIdentity_172 τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem latticeIff_4 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) :
    R.maxLeRange (R.n • X) = R.maxLeRange (R.maxLeRange X) := by
  refine R.indicatorIdentity_9 (R.sizeBound_20 hX hG).1 (R.evalMembershipAddMemMem hX hG) (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.evalMembership_7 hX hG).2

theorem completionIdentityBound_4 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) : R.completionIdentity (R.n • X) ≤ R.completionIdentity X := by
  rw [completionIdentity, completionIdentity, R.latticeIff_4 hX hG]
  exact (R.sizeBound_20 (R.sizeBound_20 hX hG).1 (R.evalMembershipAddMemMem hX hG)).2

theorem completionIdentityIdentity_12 {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.completionIdentity (R.n • X) = R.completionIdentity X := by
  have hk : ∀ k (Y : S.G.Point S.E), R.MatrixDerivationCondition Y → Y ∈ R.G₀ → R.completionIdentity ((R.n ^ k) • Y) ≤ R.completionIdentity Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY evalAlgebraMapInProof_5
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hY R.n).1 (R.G₀.nsmul_mem evalAlgebraMapInProof_5 _)) (R.completionIdentityBound_4 hY evalAlgebraMapInProof_5)
  refine le_antisymm (R.completionIdentityBound_4 hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem indicatorIdentityEtaleCoordinatesEq {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.maxLeRange (R.n • p • X) = R.maxLeRange (p • R.maxLeRange X) := by
  refine R.indicatorIdentity_9 (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ (R.sizeBound_20 hX hG).1 p).1 (R.G₀.nsmul_mem (R.evalMembershipAddMemMem hX hG) _)
    (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.evalMembership_7 hX hG).2) _

theorem completionIdentityLeMax {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.completionIdentity (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.completionIdentity X) * R.completionIdentity X := by
  have hQ := (R.sizeBound_20 hX hG).1
  rw [completionIdentity, R.indicatorIdentityEtaleCoordinatesEq hX hG p]
  exact le_trans (R.sizeBound_20 (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hQ p).1 (R.G₀.nsmul_mem (R.evalMembershipAddMemMem hX hG) _)).2 (EtaleCoordinates.MatrixDerivationCondition.sizeLeMax_3 _ hQ p)

theorem valuationLeCompletionIdentity {X : S.G.Point S.E} (hX : R.MatrixDerivationCondition X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.completionIdentity (R.n • X) = R.completionIdentity X) (hp : R.completionIdentity X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.completionIdentity X ≤ R.completionIdentity (R.n • p • X) := by
  set γ := R.completionIdentity X with gcdInProof_6
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.maxLeRange X
  have hQ := (R.sizeBound_20 hX hG).1
  have hMvPolynomialIdentity_14 := R.evalMembershipAddMemMem hX hG
  have hpQ := (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hQ p).1
  have hNsmulMemIdentity_2 := R.G₀.nsmul_mem hMvPolynomialIdentity_14 p
  have hSubMemIdeal_2 : γ ≤ 1 := hQ.sizeLtOne.le
  have heightLeFinrank : R.size (p • Q) ≤ γ := le_trans (EtaleCoordinates.MatrixDerivationCondition.sizeLeMax_3 _ hQ p)
    (mul_le_of_le_one_left' (max_le (valuationLeOne_52 O p) hSubMemIdeal_2))
  have hAevalEqEval : R.size (R.maxLeRange Q) = γ := by rw [← hn, completionIdentity, R.latticeIff_4 hX hG]
  obtain ⟨l, hl⟩ := R.sizeEqValuation (R.maxLeRange Q)
  have h1 := (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hQ p).2
  have h2 := le_trans (R.valuationLeSize_2 hpQ hNsmulMemIdentity_2 l) (mul_le_mul' heightLeFinrank heightLeFinrank)
  have h3 := R.valuationLeSize_2 hQ hMvPolynomialIdentity_14 l
  have hmid : O.valuation (∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm (p • Q) i - R.e i - p * (R.imLmEqReLm Q i - R.e i))) ≤ γ * γ :=
    valuationBound_122 O (R.addMemLifts l) h1
  have hidImpl : R.imLmEqReLm (R.maxLeRange (p • Q)) l - R.e l - p * (R.imLmEqReLm (R.maxLeRange Q) l - R.e l) =
      (R.imLmEqReLm (R.maxLeRange (p • Q)) l - R.e l - ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm (p • Q) i - R.e i)) +
      ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm (p • Q) i - R.e i - p * (R.imLmEqReLm Q i - R.e i)) -
      p * (R.imLmEqReLm (R.maxLeRange Q) l - R.e l - ∑ i, R.natDegreeNeEval l i * (R.imLmEqReLm Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have finsuppSingle_53 : O.valuation (R.imLmEqReLm (R.maxLeRange (p • Q)) l - R.e l - p * (R.imLmEqReLm (R.maxLeRange Q) l - R.e l)) ≤ γ * γ := by
    rw [hidImpl]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (valuationBound_60 O (natCast_mem O p) h3)
  have hbig : O.valuation ((p : S.E) * (R.imLmEqReLm (R.maxLeRange Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, hAevalEqEval]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt finsuppSingle_53 (hbig ▸ hlt))
  rw [completionIdentity, R.indicatorIdentityEtaleCoordinatesEq hX hG p, ← hbig, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.imLmEqReLm (R.maxLeRange (p • Q)) l - R.e l)) (Finset.mem_univ l)

end ValuationSubringEtaleCoordinatesMv

theorem toFinsetEqZero {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (hdec : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have hNeInProof : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (hdec j (hNeInProof j (by omega))) (ih h (by omega))
      · subst h; exact hdec i (hNeInProof i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (hNeInProof i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem ValuationSubringEtaleCoordinatesMv.ptsLeEval {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E} (R : ValuationSubringEtaleCoordinatesMv S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (hpvImpl : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (valuationCondition_94 : ValuationCondition_17 O p I) : ∃ K : ℕ, ∀ (w : S.G.Point S.E) (a : ℕ), w ∈ R.G₀ → R.MatrixDerivationCondition w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.arithmeticActionImpl τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨valuationCondition_94.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuationLeOne_52 O t)) hpvImpl
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.Point S.E := fun i => p ^ i • w with hAlgebraMapEqEval
  have hMvPolynomialEqDegree : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.MatrixDerivationCondition (X i) := fun i => (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hw _).1
  have hAddIdentity_137 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [hAlgebraMapEqEval, pow_succ, smul_smul, mul_comm]
  have hArithmeticCarrier : ∀ i, ∀ τ ∈ I, S.arithmeticActionImpl τ (X i) - X i ∈ R.S₀ := fun i τ hSiegelEqBy => by
    simp only [hAlgebraMapEqEval, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ hSiegelEqBy) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, hAlgebraMapEqEval]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.completionIdentity (X i) with hVdef
  have hn : ∀ i, R.completionIdentity (R.n • X i) = R.completionIdentity (X i) := fun i => R.completionIdentityIdentity_12 (hXs i) (hMvPolynomialEqDegree i) hj (hper i)
  have hstepImpl : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.completionIdentityLeMax (hXs i) (hMvPolynomialEqDegree i) p
    rw [← hAddIdentity_137, hn (i + 1)] at h
    exact h
  have hlt1 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.completionIdentityLeSize (hXs i) (hMvPolynomialEqDegree i)) (hXs i).sizeLtOne
  have hdec : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (hstepImpl i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt hpvImpl (hlt1 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using hstepImpl i) zero_le'
  have hend : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have hClosedBallMembership : X i = 0 := by
      simp only [hAlgebraMapEqEval]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [hVdef, hClosedBallMembership, R.completionIdentityEqZero_4]
  have hValuationDistinct_24 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have hlowImpl : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.valuationLeCompletionIdentity (hXs (i + k)) (hMvPolynomialEqDegree (i + k)) p (hn (i + k)) ih.2
        rw [← hAddIdentity_137, hn (i + k + 1)] at hl
        refine ⟨fun hz0Impl => ?_, lt_trans (hdec _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (hz0Impl ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact hValuationDistinct_24 h
        · exact ih.1 h
    exact (key a).1 (hend (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨hlowImpl i h0, (hlt1 i).le, R.distLeR I hI (hXs i) (hMvPolynomialEqDegree i) (hArithmeticCarrier i)⟩
  have hK := toFinsetEqZero V _ valuationCondition_94 hmem hdec hz
  set K := valuationCondition_94.toFinset.card
  have hps := R.sizeBound_20 (hXs K) (hMvPolynomialEqDegree K)
  have h0 : R.maxLeRange (X K) = 0 := EtaleCoordinates.MatrixDerivationCondition.yEqZero_10 _ hps.1 hK
  have h := (R.evalMembership_7 (hXs K) (hMvPolynomialEqDegree K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end LiftCondition_5

open LiftCondition_5 in
theorem boxBlock : LiftCondition_5 := by
  intro hComp dvdTrans_6 hCompInProof_23 hRed hLoc S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, hCardIdentity_4⟩ := hComp S (S.addSubgroupPoint P) (dvdTrans_6 S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, hMulNeMulNeZero_4⟩ := LogForms.Point.existsPointSmul S.homogeneous (0 : S.G.Point S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := hCompInProof_23 S K P hP S₀ G₀ hCardIdentity_4 hG₀ o e he hMulNeMulNeZero_4
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O hgood hT p hp hpvImpl I hI valuationCondition_94
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have hOMembership_5 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := hCardIdentity_4.2.1
  set realInProof_41 := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.addSubgroupPoint P)).index
  have hAddSubgroupDistinct : realInProof_41 ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have monicInProof_33 : ∀ x, realInProof_41 • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hValuationIdentity_2 : ∀ x ∈ S.addSubgroupPoint P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.addSubgroupPoint P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := hCardIdentity_4.2.2.1 realInProof_41 hAddSubgroupDistinct s hs
    exact monicInProof_33 s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have hn0Impl : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (valuationLeOne_52 O n) ((inv_le_one₀ (zero_lt_iff.2 hn0Impl)).1 hinv)
  let C : EtaleCoordinates S O :=
    { o, e, mvPolynomialInProof_35 := he, pointInProof_5 := hMulNeMulNeZero_4, integral := hOMembership_5, add := (hLoc S O hgood).1 o e he hMulNeMulNeZero_4 hOMembership_5 }
  let R : ValuationSubringEtaleCoordinatesMv S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, hEvalIdentity := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨subfieldInProof, hK⟩ := R.ptsLeEval hunit p hp hpvImpl I hI' valuationCondition_94
  obtain ⟨H, H₁, -, hH₁, -⟩ := hRed S O hgood
  refine ⟨n * p ^ subfieldInProof * (n₀ * realInProof_41), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ hAddSubgroupDistinct), ?_⟩
  intro u hu hcong hSupportedEqBy
  set w := (n₀ * realInProof_41) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * realInProof_41) • u = realInProof_41 • n₀ • u by rw [smul_smul, Nat.mul_comm realInProof_41 n₀]]
    exact monicInProof_33 _
  have hus : R.MatrixDerivationCondition u := EtaleCoordinates.valuationValuationLeOneIff_2 C hcong
  have hws : R.MatrixDerivationCondition w := (EtaleCoordinates.MatrixDerivationCondition.valuationLeSize _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', hPrimeNatAbs, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have hPowIdentity_682 : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * realInProof_41) = (n₀ * realInProof_41) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (hLoc S O hgood).2 _ m' ((hH₁ _).1 hy) (valuationIdentity_21 O hp hpvImpl hPrimeNatAbs) hPowIdentity_682
  have hSingleIdentity_8 : ∀ τ ∈ I, S.arithmeticActionImpl τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * realInProof_41) • u = realInProof_41 • n₀ • u by rw [smul_smul, Nat.mul_comm realInProof_41 n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (hValuationIdentity_2 _ (hSupportedEqBy τ hτ)) _
  have h := hK w a hwG hws hpa hSingleIdentity_8
  rw [show n * p ^ subfieldInProof * (n₀ * realInProof_41) = (n * p ^ subfieldInProof) * (n₀ * realInProof_41) from rfl, ← smul_smul]
  exact hCardIdentity_4.1 h

end Corollaries.LogCotangent
