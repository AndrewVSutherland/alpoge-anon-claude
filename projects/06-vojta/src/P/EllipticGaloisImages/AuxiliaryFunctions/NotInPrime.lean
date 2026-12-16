module

public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubmoduleEquivMapOfInjective

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

def CardZModCondition (p : ℕ) : Type := Sub p

abbrev matrixZMod_3 (p : ℕ) := CardZModCondition p → ℤ → matrixZMod_2 p → ℤ

variable {p : ℕ} [Fact p.Prime]

instance : HMul (matrixZMod_2 p) (CardZModCondition p) (CardZModCondition p) := ⟨fun g ψ => valuationStrictBound g 1 ψ⟩
instance : HMul (CardZModCondition p) (matrixZMod_2 p) (CardZModCondition p) := ⟨fun ψ h => valuationStrictBound 1 h ψ⟩
instance : Finite (CardZModCondition p) := inferInstanceAs (Finite (Sub p))

def matrixZModZMod_3 : matrixZMod_2 p →ₗ[ZMod p] matrixZMod_2 p where
  toFun := adjugate
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  map_smul' k X := by simp [adjugate_smul]

namespace CardZModCondition
def subalgebraInProof (ψ : CardZModCondition p) (t : ℕ × ℕ) : Prop := MvPolynomialSubringCondition t.1 ψ
def adjugateFactorial (ψ : CardZModCondition p) : CardZModCondition p := Submodule.map matrixZModZMod_3 ψ
def notInPrime (ψ : Sub p) (X : matrixZMod_2 p) : Prop := NegZeroBoxCondition ψ X ∨ Module.finrank (ZMod p) ψ = 2 ∧ X ∈ ψ

variable {ψ : CardZModCondition p} {t : ℕ × ℕ} {g : matrixZMod_2 p}

theorem mulIdentity_536 (g h g' h' : matrixZMod_2 p) (U : Sub p) : valuationStrictBound g h (valuationStrictBound g' h' U) = valuationStrictBound (g * g') (h' * h) U :=
  (Submodule.map_comp _ _ _).symm.trans (congrArg (Submodule.map · U) (LinearMap.ext fun X => by
    simp [Matrix.mul_assoc]))
theorem nIdentity_2 (U : Sub p) : valuationStrictBound 1 1 U = U :=
  (congrArg (Submodule.map · U) (LinearMap.ext fun X => by simp)).trans (Submodule.map_id U)
theorem sumIdentity_32 (g h : matrixZMod_2 p) (ψ : CardZModCondition p) : g * ψ * h = valuationStrictBound g h ψ := (mulIdentity_536 _ _ _ _ _).trans (by simp)
@[simp] protected theorem matrixZModIdentity_9 (ψ : CardZModCondition p) : (1 : matrixZMod_2 p) * ψ = ψ := nIdentity_2 ψ
@[simp] protected theorem matrixZModIdentity_11 (ψ : CardZModCondition p) : ψ * (1 : matrixZMod_2 p) = ψ := nIdentity_2 ψ
theorem mulIdentity_256 (g h : matrixZMod_2 p) (ψ : CardZModCondition p) : g * (h * ψ) = (g * h) * ψ := (mulIdentity_536 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem mulIdentity_395 (g h : matrixZMod_2 p) (ψ : CardZModCondition p) : g * (ψ * h) = g * ψ * h := (mulIdentity_536 _ _ _ _ _).trans (by simp [sumIdentity_32])
theorem mulIdentity_425 (g h : matrixZMod_2 p) (ψ : CardZModCondition p) : ψ * g * h = ψ * (g * h) := (mulIdentity_536 _ _ _ _ _).trans (by rw [mul_one]; rfl)
theorem adjugateEqX (X : matrixZMod_2 p) : X.adjugate.adjugate = X := by simp [adjugate_adjugate]
theorem adjoinIffMvPolynomial (U : Sub p) (X : matrixZMod_2 p) : X.adjugate ∈ Submodule.map matrixZModZMod_3 U ↔ X ∈ U :=
  ⟨fun ⟨Y, a, (b : Y.adjugate = _)⟩ => by rwa [← adjugateEqX X, ← b, adjugateEqX], fun a => ⟨X, a, rfl⟩⟩
theorem submoduleIff_42 (U : Sub p) (X : matrixZMod_2 p) : NegZeroBoxCondition (Submodule.map matrixZModZMod_3 U) X.adjugate ↔ NegZeroBoxCondition U X := by
  have k : ∀ Y, zMod_12 X.adjugate (matrixZModZMod_3 Y) = zMod_12 X Y := fun Y => by
    simp [addIdentity_167, matrixZModZMod_3, adjugate_fin_two]; ring
  exact ⟨fun a Y b => k Y ▸ a _ ⟨Y, b, rfl⟩, fun a _ ⟨Y, b, e⟩ => e ▸ (k Y).trans (a Y b)⟩
theorem finrankIdentity_66 (U : Sub p) : Module.finrank (ZMod p) (Submodule.map matrixZModZMod_3 U) = Module.finrank (ZMod p) U :=
  (Submodule.equivMapOfInjective matrixZModZMod_3 (Function.LeftInverse.injective (f := matrixZModZMod_3) (g := matrixZModZMod_3) adjugateEqX) U).finrank_eq.symm
theorem adjugateFactorialIdentity_3 (ψ : CardZModCondition p) : ψ.adjugateFactorial.adjugateFactorial = ψ :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext adjugateEqX)).trans
    (Submodule.map_id _))
theorem adjugateFactorialEqAdjugate (ψ : CardZModCondition p) (h : matrixZMod_2 p) : (ψ * h).adjugateFactorial = h.adjugate * ψ.adjugateFactorial :=
  (Submodule.map_comp _ _ _).symm.trans ((congrArg (Submodule.map · (ψ : Sub p)) (LinearMap.ext fun X => by
    simp [matrixZModZMod_3, adjugate_mul_distrib])).trans (Submodule.map_comp _ _ _))
theorem subalgebraInProof.left (h : ψ.subalgebraInProof t) (hg : g.det ≠ 0) : (g * ψ).subalgebraInProof t := H.submoduleEquivMapOfInjective hg (by simp) h
theorem subalgebraInProof.right (h : ψ.subalgebraInProof t) (hg : g.det ≠ 0) : (ψ * g).subalgebraInProof t := H.submoduleEquivMapOfInjective (by simp) hg h
theorem subalgebraInProof.countableLeIntermediateField (h : ψ.subalgebraInProof t) : ψ.adjugateFactorial.subalgebraInProof t := ⟨(finrankIdentity_66 _).trans h.1, h.2.imp
  (And.imp_right fun a X b => by simpa [det_adjugate] using a _ ((submoduleIff_42 ψ X.adjugate).1 (by rwa [adjugateEqX])))
  (And.imp_right fun ⟨X, a, b⟩ => ⟨_, (adjoinIffMvPolynomial ψ X).2 a, by simpa [det_adjugate] using b⟩)⟩
theorem subalgebraInProof.conj (h : ψ.subalgebraInProof t) {s : ZMod p} (hs : s ≠ 0) : (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s] : CardZModCondition p).subalgebraInProof t :=
  (h.left (by simpa using hs)).right (by simpa using hs)
end CardZModCondition

def DetModularGroupCondition (t : ℕ × ℕ) (N₀ m₀ : ℕ) (c : matrixZMod_3 p) (F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ) : Prop :=
  0 < N₀ ∧ p ^ 2 ≤ m₀ ∧ ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t →
    (∀ X, SummableExpCondition p m₀ (F ψ X) fun k => (c ψ ((k : ℤ) - m₀) X : ℂ)) ∧
    (∀ X τ, F ψ X (ModularGroup.S • τ) =
      ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zMod_12 X Y) * F ψ Y τ) ∧
    (∀ m X, (2 * p : ℤ) ∣ c ψ m X) ∧
    (∀ m X, m < -(m₀ : ℤ) → c ψ m X = 0) ∧
    (∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c ψ m X = 0) ∧
    (∀ X, X.det = 0 → X ≠ 0 → c ψ 0 X = N₀ * wt t.1 t.2 ψ X 0) ∧
    (∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
      N₀ * wt t.1 t.2 ψ X m / 2 ≤ c ψ (-(m : ℤ)) X ∧ c ψ (-(m : ℤ)) X ≤ 2 * N₀ * wt t.1 t.2 ψ X m) ∧
    (∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X) ∧
    (∀ m X, c ψ.adjugateFactorial m X.adjugate = c ψ m X) ∧
    ∀ (u : GL (Fin 2) (ZMod p)) m X,
      c ((u : matrixZMod_2 p) * ψ * ((u⁻¹ : GL (Fin 2) (ZMod p)) : matrixZMod_2 p)) m
        ((u : matrixZMod_2 p) * X * (u⁻¹ : GL (Fin 2) (ZMod p))) = c ψ m X

theorem expansionInversion {i y N m₀ : ℕ} {c F} (h0 : 0 < N) (h1 : p ^ 2 ≤ m₀)
    (h : ∀ U : Sub p, MvPolynomialSubringCondition i U → SubMatrixZModExpansionNonunitsData i y N m₀ c F U) : DetModularGroupCondition (i, y) N m₀ c F :=
  ⟨h0, h1, fun U k => have a := h U k
    ⟨a.expansion, a.inversion, a.dvd, a.low, a.off, a.const, a.polar,
      fun g h m X => by rw [CardZModCondition.sumIdentity_32]; exact a.move _ _ (by simp) m X, a.adj _ (CardZModCondition.adjoinIffMvPolynomial U),
      fun u m X => by rw [CardZModCondition.sumIdentity_32]; exact a.move _ _ (by rw [← det_mul, u.mul_inv, det_one]) m X⟩⟩

theorem valueNonneg_26 (i y : ℕ) (U : Sub p) (X : matrixZMod_2 p) (m : ℝ) : 0 ≤ wt i y U X m := by
  unfold wt; positivity

def finsuppSingle (c : matrixZMod_3 p) (ψ : CardZModCondition p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (matrixZMod_4 a b d)

noncomputable def iccZMod_3 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ finsuppSingle c ψ a b d

noncomputable def zModFinsuppSingle (c : matrixZMod_3 p) (ψ : CardZModCondition p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (finsuppSingle c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def zModMatrixZMod (k : Fin 2) (c : matrixZMod_3 p) (ψ : CardZModCondition p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then matrixZMod_4 (x.1 + 1 : ℕ) x.2 0
      else matrixZMod_4 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def iccZMod (k : Fin 2) (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * finsuppSingle c ψ a b d

noncomputable def qParamIccZMod (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) *
    iccZMod_3 c ψ m₀ τ₁ τ₂ * Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂)

noncomputable def qParamIccZMod_2 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) * iccZMod_3 c ψ m₀ τ₁ τ₂ *
    Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂ + zModMatrixZMod 0 c ψ τ₁)

def matrixInProof_165 : Option (ZMod p) → matrixZMod_2 p
  | none => 1
  | some k => !![0, -1; 1, k]

noncomputable def matrixModularForm (l : Option (ZMod p)) (τ : ℍ) : ℂ :=
  modularFormDiscriminant_4 0 (matrixInProof_165 l) τ / ModularForm.discriminant τ

def elimInProof_7 (k : Fin 2) (l : Option (ZMod p)) (u : Fin 2 → ZMod p) : matrixZMod_2 p :=
  if k = 0 then vecMulVec u (matrixInProof_165 l 1) else (vecMulVec u (matrixInProof_165 l 1)).adjugate

def coeffEqSupport (k : Fin 2) (c : matrixZMod_3 p) (ψ : CardZModCondition p) (l : Option (ZMod p)) : ℕ := (c ψ 0 (elimInProof_7 k l ![1, 0])).toNat

open Classical in
noncomputable def ext (k : Fin 2) (ψ : CardZModCondition p) (N₀ : ℕ) (l : Option (ZMod p)) : ℕ :=
  if ∃ u ≠ 0, CardZModCondition.notInPrime ψ (elimInProof_7 k l u) then 10 ^ 6 * N₀ else 0

noncomputable def zModMatrix_3 (n : Option (ZMod p) → ℕ) (τ : ℍ) : ℂ := ∏ l, matrixModularForm l τ ^ n l
def matrixInProof_298 (n : Option (ZMod p) → ℕ) : ℤ := ∑ l, n l * ((corollariesInProof_8 (matrixInProof_165 l) : ℤ) - p)

noncomputable def qParamInProof (k : Fin 2) (c : matrixZMod_3 p) (ψ : CardZModCondition p) (N₀ : ℕ) (τ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * ext k ψ N₀ none) * zModMatrix_3 (coeffEqSupport k c ψ + ext k ψ N₀) τ

def icc (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def modularFormDiscriminant_3 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (12 * coeffEqSupport 0 c ψ none) * qParamIccZMod c ψ m₀ τ₁ τ₂ ^ 24 * (qParamInProof 0 c ψ N₀ τ₁ * qParamInProof 1 c ψ N₀ τ₂) /
    (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀

def iccZMod_2 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ iccZModMatrixZMod : ℕ) : ℤ :=
  matrixInProof_298 (coeffEqSupport 0 c ψ) - 24 * iccZMod 0 c ψ m₀

noncomputable def iccZModIcc (k : Fin 2) (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ N₀ : ℕ) : ℤ :=
  24 * iccZMod k c ψ m₀ - matrixInProof_298 (coeffEqSupport k c ψ + ext k ψ N₀) - p * icc c ψ m₀

noncomputable def mvPowerSeriesSubring (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (subringInProof_6 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (subringInProof_48 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * finsuppSingle c ψ a b d).toNat

noncomputable def zModStdAddChar_2 (F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ) (ψ : CardZModCondition p) (Y : matrixZMod_2 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

open Classical in
noncomputable def mvPolynomialInProof_27 (c : matrixZMod_3 p) (ψ : CardZModCondition p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

structure CoreMatrixZModSubringQParamData (c : matrixZMod_3 p) (m₀ N₀ : ℕ) (t : ℕ × ℕ) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → subringInProof_6 p) (n : ℕ) (m : CardZModCondition p → Fin r → Fin r → subringInProof_6 p)
    (R : CardZModCondition p → ℍ → ℍ → ℂ) : Prop extends Core t.1 N₀ A r b β n m R where
  agree : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
    R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂
  natAbsBound_2 : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A
  shape : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∃ G : MvPowerSeries (Fin 2) (subringInProof_6 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * mvPowerSeriesSubring c ψ m₀)

def PositivityCountCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : matrixZMod_3 p) F (A : ℕ), 37 ≤ p → t ≠ 0 →
  DetModularGroupCondition t N₀ m₀ c F → (∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) → A ≤ 10 ^ 8 * p * N₀ →
  ∃ r b β n m R, CoreMatrixZModSubringQParamData c m₀ N₀ t A r b β n m R
def PrimeMatrixZModCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] t N₀ m₀ (c : matrixZMod_3 p) F, 37 ≤ p → t ≠ 0 →
  DetModularGroupCondition t N₀ m₀ c F → ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → iccZModIcc 1 c ψ m₀ N₀ = iccZModIcc 0 c ψ.adjugateFactorial m₀ N₀ ∧
    ∀ g : SL(2, ZMod p), iccZModIcc 0 c (g.1 * ψ) m₀ N₀ = iccZModIcc 0 c ψ m₀ N₀

end LargeGaloisImage.E
