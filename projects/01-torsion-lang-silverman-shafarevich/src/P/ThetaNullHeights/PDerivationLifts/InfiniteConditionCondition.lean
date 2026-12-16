module
public import P.ThetaNullHeights.GradedReductionModels.RedCoord

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

def ModelInProof.FrameDimCondition_5 {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} {R : Type} [CommRing R]
    [Algebra k R] (M : ModelInProof 𝒮 R) (p : ℕ) (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord R) :
    Prop :=
  ∃ (δ : M.carrierInProof_5 → R) (frameDim : 𝒮.Frame → Fin 𝒮.dim → M.subgroupGtArithmeticAction.formsImpl)
    (ϖ : 𝒮.Frame → 𝒮.Coord → Fin 𝒮.dim → M.subgroupGtArithmeticAction.formsImpl), MapAddDepMapMulLeftEqAddData p M.subgroupGtArithmeticAction.base 1 δ ∧
    (∀ f, M.subgroupGtArithmeticAction.BasePartCondition p (M.partDerivative f) δ (frameDim f) (ϖ f)) ∧
    ∀ l f, P l f = M.funcDualNumber.polynomial l.1 l.2 (frameDim f) (ϖ f)

def GenIndexLocRedData.GenCoordCondition {k : Type} [Field k] {𝒮 : UltrafilterTendstoTendstoCharZero k} (𝒜 : GenIndexLocRedData 𝒮) (p : ℕ)
    (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red) : Prop :=
  𝒜.gen.FrameDimCondition_5 p (fun l f => map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) (P l f)) ∧
    ∀ a, (𝒜.loc a).FrameDimCondition_5 p fun l f => map ((𝒜.loc a).coord : 𝒮.Red →+* 𝒜.Loc a) (P l f)

def PrimeCharPCondition_21 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' : ℕ) (ι B S R K : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CharP K p] (𝒟 : BaseRedAlgebraMapOnFunData g n n' ι B S R K) (ε : R)
    (δ : B → R), MapAddDepMapMulLeftEqAddData p 𝒟.base ε δ → ∃ ϖ, 𝒟.AlgebraMapRedCondition p ε δ ϖ

theorem arithmeticAbelianHeights_163 (h : PrimeCharPCondition_153) (h' : PrimeCharPCondition_188) : PrimeCharPCondition_21 := by
  intro p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ hδ
  obtain ⟨δ', hLe_2⟩ := h p g n n' ι B S R K 𝒟 ε δ hδ
  exact h' p g n n' ι B S R K 𝒟 ε δ δ' hLe_2

def PrimeCharPCondition_213 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : UltrafilterTendstoTendstoCharZero k) (R : Type)
    [CommRing R] [Nontrivial R] [Algebra k R] (M : ModelInProof 𝒮 R), ∃ P, M.FrameDimCondition_5 p P

def ArithmeticAbelianHeightsCondition_239 : Prop := PrimeCharPCondition_72 → PrimeCharPCondition_49 → PrimeCharPCondition_21 → PrimeCharPCondition_213

def PrimeCharPCondition_136 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] (M : ModelInProof 𝒮 R)
    (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord R) (l : 𝒮.RankFuncCarrier) (f : 𝒮.Frame)
    (Q : MvPolynomial 𝒮.Coord R) (κ : R), M.FrameDimCondition_5 p P →
    IsUnit (M.coord (𝒮.red (𝒮.jacobian f))) →
    (∀ δ ϖ, MapAddDepMapMulLeftEqAddData p M.subgroupGtArithmeticAction.base 1 δ → M.subgroupGtArithmeticAction.AlgebraMapRedCondition p 1 δ ϖ →
      eval (fun i => δ (algebraMap _ _ (𝒮.frame f i))) Q =
        κ * M.coord (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * M.funcDualNumber.matrixInProof_156 (RingHom.id R)
          l.1 l.2 fun a => M.funcDualNumber.finrankEqLogHeight (RingHom.id R) (ϖ a)) → Q = C κ * P l f

def ArithmeticAbelianHeightsCondition_373 : Prop :=
  PrimeCharPCondition_49 → PrimeCharPCondition_21 → PrimeCharPCondition_17 → InfiniteMvPolynomialCondition_6 → PrimeCharPCondition_136

def PrimeCharPCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮), ∃ P, 𝒜.GenCoordCondition p P

def AbcRelativeFixedDegreeCondition : Prop := PrimeCharPCondition_213 → PrimeCharPCondition_136 → PrimeCharPCondition_17 → PrimeCharPCondition

def PrimeCharPCondition_125 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.GenCoordCondition p P →
    ∀ (t : kˣ) (z : k) l f,
      eval₂ (C.comp ((𝒜.toAlgebraSubtype t).redInProof_5 : 𝒮.Red →+* 𝒮.Red))
        (fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p)) (P l f) =
          (t : k) ^ 𝒮.expBound p • P l f

def ArithmeticAbelianHeightsCondition_277 : Prop := PrimeCharPCondition_195 → PrimeCharPCondition_17 → PrimeCharPCondition_136 → PrimeCharPCondition_125

def PrimeCharPCondition_220 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Infinite k] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.GenCoordCondition p P →
    ∀ l f, (P l f).totalDegree ≤ 𝒮.dim ∧
      (∀ I : 𝒮.Coord →₀ ℕ, (P l f).coeff I = 0 ∨
        ∃ d : ℕ, (d : ℤ) + p * (I.degree : ℕ) = 𝒮.expBound p ∧ (P l f).coeff I ∈ 𝒮.grade d) ∧
      ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (z : A),
        eval₂ x (fun i => t i + z * x (𝒮.red (𝒮.frame f i)) ^ p) (P l f) = eval₂ x t (P l f)

def ArithmeticAbelianHeightsCondition_244 : Prop :=
  MatrixMvPolynomialCondition_19 → SubmoduleGradedAlgebraCondition → InfiniteMvPolynomialCondition_4 → PrimeCharPCondition_125 → PrimeCharPCondition_220

def PrimeCharPCondition_207 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.GenCoordCondition p P →
    ∀ l (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.ElimCondition_2 x →
      MapAddDepMapMulLeftEqAddData p (x.comp 𝒮.red) 1 δ → ∀ f f',
        x (𝒮.red (𝒮.jacobian f')) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f (P l f) =
          x (𝒮.red (𝒮.jacobian f)) ^ (p * 𝒮.dim) * 𝒮.valueImpl x δ f' (P l f')

def ArithmeticAbelianHeightsCondition_355 : Prop := PrimeCharPCondition_72 → PrimeCharPCondition_88 → PrimeCharPCondition_207

def PrimeCharPCondition_197 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒮 : UltrafilterTendstoTendstoCharZero k)
    (𝒜 : GenIndexLocRedData 𝒮) (P : 𝒮.RankFuncCarrier → 𝒮.Frame → MvPolynomial 𝒮.Coord 𝒮.Red), 𝒜.GenCoordCondition p P →
    ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) (t : 𝒮.Coord → A) (f : 𝒮.Frame), 𝒜.RegularImpl x →
      x (𝒮.red (𝒮.jacobian f)) ≠ 0 → ∃ l, eval₂ x t (P l f) ≠ 0

def ArithmeticAbelianHeightsCondition_314 : Prop := PrimeCharPCondition_169 → PrimeCharPCondition_197

def InfiniteConditionCondition : Prop := InfiniteCondition → PrimeCharPCondition_75 → PrimeCharPCondition_83

theorem arithmeticAbelianHeights_183 (h₁ : PrimeCharPCondition) (h₂ : PrimeCharPCondition_220) (h₃ : PrimeCharPCondition_207)
    (h₄ : PrimeCharPCondition_197) : PrimeCharPCondition_75 := by
  intro p _ k _ _ _ 𝒮 𝒜
  obtain ⟨P, hP⟩ := h₁ p k 𝒮 𝒜
  exact ⟨P, fun l => ⟨fun f => (h₂ p k 𝒮 𝒜 P hP l f).1, fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.1,
    fun f => (h₂ p k 𝒮 𝒜 P hP l f).2.2, h₃ p k 𝒮 𝒜 P hP l⟩, h₄ p k 𝒮 𝒜 P hP⟩

end Arithmetic.AbelianHeights.PDerivationLifts
