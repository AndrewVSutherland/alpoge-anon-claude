module
public import P.ThetaNullHeights.GradedReductionModels.ConePrimeCondition
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial PDerivationLifts

theorem iffRoot (𝒞 : Cone) (g e b : ℕ) :
    𝒞.RootMvPolynomialCondition g e b ↔ ∃ p₁, 𝒞.RootMvPolynomialCondition_2 g e b p₁ :=
  ⟨fun ⟨root, q, p₁, h⟩ => ⟨p₁, root, q, h⟩, fun ⟨p₁, root, q, h⟩ => ⟨root, q, p₁, h⟩⟩

theorem rootHp {𝒞 : Cone} {g e b p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (h : 𝒞.RootMvPolynomialCondition_2 g e b p₁) : 𝒞.RootMvPolynomialCondition_2 g e b p₂ := by
  obtain ⟨root, q, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨root, q, h₁, h₂, h₃, fun p _ hp' => h₄ p (hp.trans_lt hp')⟩

theorem hpTransLt {𝒞 : Cone} {g e b : ℕ} {p₁ p₂ : ℕ → ℕ} (hp : ∀ d, p₁ d ≤ p₂ d)
    (h : 𝒞.PrimeSubfieldCondition_5 g e b p₁) : 𝒞.PrimeSubfieldCondition_5 g e b p₂ :=
  fun d p _ hp' => h d p ((hp d).trans_lt hp')

theorem arithmeticAbelianHeights_354 {𝒞 : Cone} {c c' : ℕ} (hc : c ≤ c') (h : 𝒞.PolynomialMvPolynomialCondition_15 c) :
    𝒞.PolynomialMvPolynomialCondition_15 c' := by
  obtain ⟨q, hq, hsum⟩ := h
  exact ⟨q, hq, hsum.trans hc⟩

theorem existsIntegralLeRfl (𝒞 : Cone) : ∃ c, 𝒞.PolynomialMvPolynomialCondition_15 c := by
  choose q hq using 𝒞.integral
  exact ⟨_, q, fun y _ => hq y, le_rfl⟩

theorem sumLeCardNsmulMulLeMulRight {𝒞 : Cone} {s : ℕ} (h : 𝒞.CardEqnCondition s) :
    𝒞.PolynomialMvPolynomialCondition_15 (s * s) := by
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := h
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.1⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem maxLeMaxAddLeAddLe {p₁ p₂ b b' c c' : ℕ} (hp : p₁ ≤ p₂) (hb : b ≤ b') (hc : c ≤ c') :
    maxInProof_11 p₁ b c ≤ maxInProof_11 p₂ b' c' :=
  max_le_max hp (add_le_add hb hc)

theorem primrecGt_23 : Primrec fun x : ℕ × ℕ × ℕ => maxInProof_11 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem computableGt_158 : Computable fun x : ℕ × ℕ × ℕ => maxInProof_11 x.1 x.2.1 x.2.2 :=
  primrecGt_23.to_comp

theorem primrecGt_3 :
    Primrec fun x : ℕ × ℕ × ℕ => maxInProof_57 x.1 x.2.1 x.2.2 :=
  Primrec.nat_max.comp Primrec.fst (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem computableGt_265 :
    Computable fun x : ℕ × ℕ × ℕ => maxInProof_57 x.1 x.2.1 x.2.2 :=
  primrecGt_3.to_comp

theorem gLtMul {g : ℕ} (hg : 0 < g) : g < g * arithmeticAbelianHeights_2 g - 2 := by
  have h : 5 ≤ arithmeticAbelianHeights_2 g := by
    unfold arithmeticAbelianHeights_2
    omega
  have := Nat.mul_le_mul_left g h
  omega

theorem depthLeAdd_3 (hred : ConePrimeCondition_9) (hoff : ConePrimeCondition_15)
    (primrecInProof_90 : ConePrimeCondition_12) {𝒞 : Cone} {c : ℕ} (hc : 𝒞.PolynomialMvPolynomialCondition_15 c) {p : ℕ}
    [Fact p.Prime] {k D : Type} [Field k] [Infinite k] [Finite D]
    {x : D → Pt p (𝒞.θ ⊕ 𝒞.η) k} (hx : ∀ j, 𝒞.IsPointInProof (x j)) {g e b b' : ℕ} (hb : b ≤ b')
    (hCardBound_12 : b = b' ∨ 0 < b ∨ g < e) (hp : b' + c < p) {P : 𝒞.Φ → idealMvPowerSeries k 𝒞.depth}
    (hP : 𝒞.PrimeDepthHomogeneousRootData x g (p * e + b) P) :
    ∃ P' : 𝒞.Φ → idealMvPowerSeries k 𝒞.depth, 𝒞.PrimeDepthHomogeneousRootData x g (p * e + b') P' ∧
      ∀ f, (P' f).totalDegree ≤ p * (e + 1) := by
  have hQ : ∃ Q : 𝒞.Φ → idealMvPowerSeries k 𝒞.depth, 𝒞.PrimeDepthHomogeneousRootData x g (p * e + b') Q := by
    rcases hCardBound_12 with rfl | hCardBound_12
    · exact ⟨P, hP⟩
    have hw : ¬ p ∣ p * e + b ∨ p * g < p * e + b := by
      refine hCardBound_12.imp (fun h0 hdvd => ?_) fun hgeImpl => ?_
      · have := Nat.le_of_dvd h0 ((Nat.dvd_add_right (dvd_mul_right p e)).mp hdvd)
        omega
      · have := Nat.mul_lt_mul_of_pos_left hgeImpl (Fact.out : p.Prime).pos
        omega
    have h := primrecInProof_90 𝒞 p k D x g (p * e + b) (b' - b) P (fun j => ?_) hP
    · rwa [add_assoc, Nat.add_sub_cancel' hb] at h
    · obtain ⟨f, hf⟩ := hP.exists_ne_zero j
      exact hoff 𝒞 p k (x j) g _ (P f) (hx j).1 (hP.homogeneous f) (hP.factorialBound_2 f) hf hw
  obtain ⟨Q, hQ⟩ := hQ
  obtain ⟨P', hP', hdegImpl⟩ := hred 𝒞 c hc p k D x g _ Q hx hQ
  refine ⟨P', hP', fun f => (hdegImpl f).trans ?_⟩
  rw [mul_add, mul_one]
  omega

theorem rootLeMaxLeft (nonnegativeLeMax : ConePrimeCondition_10) (primrecInProof_91 : ConePrimeCondition_14)
    (hred : ConePrimeCondition_9) (hoff : ConePrimeCondition_15) (primrecInProof_90 : ConePrimeCondition_12) :
    ConeCondition_13 maxInProof_11 := by
  intro 𝒞 g e b b' p₁ c hg ⟨root, q, oneLeExpExp, hq, evalRenameInProof, hA⟩ hc hb hCardBound_12 d p _ hp x hx
  obtain ⟨c₀, hc₀⟩ := nonnegativeLeMax 𝒞
  obtain ⟨hsep, hByIdentity_32⟩ := hA p ((le_max_left _ _).trans_lt hp)
  obtain ⟨P, hP⟩ := primrecInProof_91 𝒞 p _ root q g (p * e + b) c₀ oneLeExpExp hq evalRenameInProof hsep (fun ω hω => by
    obtain ⟨𝒮, 𝒜, hρ, hdim, hw⟩ := hByIdentity_32 ω hω
    rw [← hdim]
    exact hc₀ p _ _ 𝒮 𝒜 _ hρ (hdim ▸ hg) hw) _ x hx
  obtain ⟨P', h, hdegImpl⟩ := depthLeAdd_3 hred hoff primrecInProof_90 hc hx hb hCardBound_12
    ((le_max_right _ _).trans_lt hp) hP
  exact ⟨P', fun f => ⟨h.homogeneous f, hdegImpl f, h.factorialBound_2 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

theorem coneConditionMax_2 (h : ConeCondition_13 maxInProof_11) :
    ConeCondition_11 maxInProof_57 :=
  fun 𝒞 g e b b' p₁ s hg hA hs =>
    h 𝒞 g e b b' p₁ (s * s) hg hA (sumLeCardNsmulMulLeMulRight hs)

theorem leMaxLeftTransLt (hred : ConePrimeCondition_9) (hoff : ConePrimeCondition_15)
    (primrecInProof_90 : ConePrimeCondition_12) : ConeCondition_15 maxInProof_11 := by
  intro 𝒞 g e b b' c p₁ hS hc hb hCardBound_12 d p _ hp x hx
  obtain ⟨P, hdegImpl, hNeInProof, hPowEqMatrix⟩ := hS d p ((le_max_left _ _).trans_lt hp) x hx
  obtain ⟨P', h, hdegImpl⟩ := depthLeAdd_3 hred hoff primrecInProof_90 hc hx hb hCardBound_12
    ((le_max_right _ _).trans_lt hp) ⟨fun f => (hdegImpl f).1, fun f => (hdegImpl f).2.2, hNeInProof,
      fun S _ _ y hy => (hPowEqMatrix S y hy).1, fun S _ _ y hy => (hPowEqMatrix S y hy).2⟩
  exact ⟨P', fun f => ⟨h.homogeneous f, hdegImpl f, h.factorialBound_2 f⟩, h.exists_ne_zero,
    fun S _ _ y hy => ⟨h.cross S y hy, h.scale S y hy⟩⟩

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
