module
public import P.EffectiveHeightBounds.WittMinpolySplitting.PrimeMvPolynomialCondition
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

section BGtPrimePrimeSetoidData

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev depthInProof_7 := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev depthInProof_14 := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev depthInProof := (Bool × depthInProof_7 𝒞 d₀ d') ⊕ depthInProof_14 d₀ d' ⊕ Fin 6

end BGtPrimePrimeSetoidData

namespace depthInProof

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : depthInProof 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def minpolyInl (c : Bool) (k : Fin d₀) : depthInProof 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def inlInr_22 (c : Bool) (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def inlInr_36 (c : Bool) (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def inlInr_35 (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def inlInr_29 (c : Bool) (j : 𝒞.η) (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def inlInr_27 (c : Bool) (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def inlInr_48 (c : Bool) (f : 𝒞.Φ) (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def inrInl_3 : depthInProof 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def inrInl_26 (k : Fin d') : depthInProof 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def inrInl_31 (k : Fin d') : depthInProof 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def inrInl_32 (k : Fin d₀) : depthInProof 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def surjectiveIffValuation (i : Fin 6) : depthInProof 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def inlInr_7 (c : Bool) : depthInProof 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def inlInProof_9 (c : Bool) : depthInProof 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def inrInl_4 : depthInProof 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (inlInr_7 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [inlInr_7] <;> infer_instance
instance (c : Bool) : DecidablePred (inlInProof_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [inlInProof_9] <;> infer_instance
instance : DecidablePred (inrInl_4 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [inrInl_4] <;> infer_instance

end depthInProof

section mulInverseCancel

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def sumInProof_6 (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def mvPolynomialInProof_109 (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (sumInProof_6 T) -
    sumInProof_6 T m)) (E.coeff m)

def mvPolynomialInProof_294 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - sumInProof_6 T m)) (E.coeff m)

end mulInverseCancel

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open depthInProof

abbrev mvPolynomialInProof_47 := MvPolynomial (depthInProof 𝒞 d₀ d') ℤ

def Cone.mvPolynomialInProof_167 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def polynomialMvPolynomial_18 (c : Bool) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (minpolyInl c k)) * Polynomial.X ^ (k : ℕ)

def polynomialMvPolynomial_9 (c : Bool) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (inlInr_22 c k)) * Polynomial.X ^ (k : ℕ)

def polynomialMvPolynomial_21 (v : Fin d' → mvPolynomialInProof_47 𝒞 d₀ d') : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def polynomialMvPolynomial_15 (c : Bool) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  polynomialMvPolynomial_21 fun k => X (inlInr_36 c k)

def polynomialMvPolynomial_25 (c : Bool) (v : Fin d₀ → mvPolynomialInProof_47 𝒞 d₀ d') : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * polynomialMvPolynomial_15 c ^ (k : ℕ)

def frameInProof_15 (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  Sum.elim (fun a => polynomialMvPolynomial_25 c fun k => X (inlInr_35 c a k))
    fun j => polynomialMvPolynomial_21 fun k => X (inlInr_29 c j k)

def polynomialMvPolynomial_27 (c : Bool) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  polynomialMvPolynomial_21 fun k => X (inlInr_27 c k)

def polynomialMvPolynomial_20 (c : Bool) (f : 𝒞.Φ) : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') :=
  polynomialMvPolynomial_21 fun k => X (inlInr_48 c f k)

def polynomialMvPolynomial_38 : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') := polynomialMvPolynomial_21 fun k => X (inrInl_26 k)

def polynomialMvPolynomial_42 : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') := polynomialMvPolynomial_21 fun k => X (inrInl_31 k)

def polynomialMvPolynomial_39 : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d') := polynomialMvPolynomial_25 true fun k => X (inrInl_32 k)

def mvPolynomialInProof_132 (c : Bool) (h : Polynomial (mvPolynomialInProof_47 𝒞 d₀ d')) : Fin d' → mvPolynomialInProof_47 𝒞 d₀ d' :=
  coeffInProof_2 (polynomialMvPolynomial_9 c) d' h

def mvPolynomialInProof_59 (E : mvPolynomialInProof_47 𝒞 d₀ d') : mvPolynomialInProof_47 𝒞 d₀ d' :=
  mvPolynomialInProof_109 (inlInr_7 true) (den true)
    (mvPolynomialInProof_109 (inlInr_7 false) (den false) (mvPolynomialInProof_109 inrInl_4 inrInl_3 E))

variable (𝒞 d₀ d')

abbrev mvPolynomialInProof_369 := Fin d' ⊕ ({G // G ∈ 𝒞.mvPolynomialInProof_167} × Fin d') ⊕ Fin d'

abbrev depthInProof_11 := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev mvPolynomialInProof_491 := (Bool × mvPolynomialInProof_369 𝒞 d') ⊕ depthInProof_11 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def mvPolynomialInProof_98 (g : ℕ) (c : Bool) : mvPolynomialInProof_369 𝒞 d' → mvPolynomialInProof_47 𝒞 d₀ d'
  | Sum.inl k => mvPolynomialInProof_132 c ((polynomialMvPolynomial_18 c).comp (polynomialMvPolynomial_15 c)) k
  | Sum.inr (Sum.inl (G, k)) => mvPolynomialInProof_132 c (aeval (frameInProof_15 c) G.1) k
  | Sum.inr (Sum.inr k) => mvPolynomialInProof_132 c
      (∑ f, polynomialMvPolynomial_20 c f * aeval (frameInProof_15 c) (𝒞.W f) ^ g - polynomialMvPolynomial_27 c ^ g) k

def mvPolynomialInProof_236 : depthInProof_11 𝒞 d' → mvPolynomialInProof_47 𝒞 d₀ d'
  | Sum.inl k => mvPolynomialInProof_132 true ((polynomialMvPolynomial_9 false).comp polynomialMvPolynomial_38) k
  | Sum.inr (Sum.inl k) => mvPolynomialInProof_132 true (polynomialMvPolynomial_42.comp polynomialMvPolynomial_38 - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => mvPolynomialInProof_132 true
      ((frameInProof_15 false v).comp polynomialMvPolynomial_38 - polynomialMvPolynomial_39 ^ 𝒞.expBound v * frameInProof_15 true v) k

def mvPolynomialInProof_298 (g a : ℕ) (c : Bool) : mvPolynomialInProof_47 𝒞 d₀ d' :=
  matrixDet_4 (polynomialMvPolynomial_9 c) d'
    (((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp (polynomialMvPolynomial_15 c) * polynomialMvPolynomial_27 c) ^ (g * a))

def mvPolynomialInProof_258 : mvPolynomialInProof_47 𝒞 d₀ d' := matrixDet_4 (polynomialMvPolynomial_9 true) d' polynomialMvPolynomial_39

def depthInProof_4 (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def supportSup_5 {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (sumInProof_6 T)

def mvPolynomialInProof_337 (E E' : mvPolynomialInProof_47 𝒞 d₀ d') : mvPolynomialInProof_47 𝒞 d₀ d' :=
  mvPolynomialInProof_294 inrInl_4 inrInl_3
    (max (supportSup_5 inrInl_4 E) (supportSup_5 inrInl_4 E'))
    (mvPolynomialInProof_294 (inlInr_7 false) (den false)
      (max (supportSup_5 (inlInr_7 false) E) (supportSup_5 (inlInr_7 false) E'))
      (mvPolynomialInProof_294 (inlInr_7 true) (den true)
        (max (supportSup_5 (inlInr_7 true) E) (supportSup_5 (inlInr_7 true) E'))
        E))

def mvPolynomialInProof_250 (g e a a' : ℕ) : mvPolynomialInProof_47 𝒞 d₀ d' :=
  X (den true) ^ a' * mvPolynomialInProof_298 g a true * mvPolynomialInProof_258 ^ (-(depthInProof_4 (𝒞 := 𝒞) g e a)).toNat

def mvPolynomialInProof_240 (g e a a' : ℕ) : mvPolynomialInProof_47 𝒞 d₀ d' :=
  X (den false) ^ a' * mvPolynomialInProof_298 g a false * mvPolynomialInProof_258 ^ (depthInProof_4 (𝒞 := 𝒞) g e a).toNat

def mvPolynomialInProof_149 (g e a a' : ℕ) : Fin 3 → mvPolynomialInProof_47 𝒞 d₀ d'
  | 0 => X (surjectiveIffValuation 0) * mvPolynomialInProof_337 (mvPolynomialInProof_240 g e a a') (mvPolynomialInProof_250 g e a a') -
      X (surjectiveIffValuation 1) * mvPolynomialInProof_337 (mvPolynomialInProof_250 g e a a') (mvPolynomialInProof_240 g e a a')
  | 1 => X (surjectiveIffValuation 0) - X (surjectiveIffValuation 2) * X (surjectiveIffValuation 3)
  | 2 => X (surjectiveIffValuation 4) * X (surjectiveIffValuation 1) + X (surjectiveIffValuation 5) * X (surjectiveIffValuation 2) - 1

def mvPolynomialInProof_146 (g e a a' : ℕ) : mvPolynomialInProof_491 𝒞 d' → mvPolynomialInProof_47 𝒞 d₀ d'
  | Sum.inl (c, i) => mvPolynomialInProof_59 (mvPolynomialInProof_98 g c i)
  | Sum.inr (Sum.inl i) => mvPolynomialInProof_59 (mvPolynomialInProof_236 i)
  | Sum.inr (Sum.inr i) => mvPolynomialInProof_149 g e a a' i

def mvPolynomialInProof_94 (a₀ : 𝒞.θ) (α : 𝒞.A) : mvPolynomialInProof_47 𝒞 d₀ d' :=
  X (den true) * X (den false) * X inrInl_3 *
    (∏ c : Bool, mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d' (Polynomial.derivative (polynomialMvPolynomial_9 c))) *
      mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d' ((Polynomial.derivative (polynomialMvPolynomial_18 c)).comp
        (polynomialMvPolynomial_15 c))) *
      mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 c) d' (polynomialMvPolynomial_27 c))) *
    mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 true) d' (frameInProof_15 true (Sum.inl a₀))) *
    mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 true) d' (aeval (frameInProof_15 true) (𝒞.Δ α))) *
    mvPolynomialInProof_59 mvPolynomialInProof_258

end System

section depthInProof_25

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open depthInProof

def wittVector_21 (x : Pt p (depthInProof 𝒞 d₀ d') S) (t : depthInProof 𝒞 d₀ d') : WittVector p S :=
  if inlInr_7 true t then x t * Ring.inverse (x (den true))
  else if inlInr_7 false t then x t * Ring.inverse (x (den false))
  else if inrInl_4 t then x t * Ring.inverse (x inrInl_3) else x t

def mvPolynomialWittVector_5 (x : Pt p (depthInProof 𝒞 d₀ d') S) : mvPolynomialInProof_47 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (wittVector_21 x)

def frameEval (c : Bool) (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Pt p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((frameInProof_15 c v).map (mvPolynomialWittVector_5 x)).eval ρ

variable [Algebra (ResidueGeometry.PrimeFieldClosure p) S]

def arithmeticAbelianHeights_14 (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth)
    (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (polynomialMvPolynomial_18 c)).map (mvPolynomialWittVector_5 x)).eval
      (((polynomialMvPolynomial_15 c).map (mvPolynomialWittVector_5 x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((polynomialMvPolynomial_20 c f).map (mvPolynomialWittVector_5 x)).eval ρ).coeff 0) ^ p *
      ev (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth (frameEval c x ρ) (P f)) ^ a *
    ((frameEval c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end depthInProof_25

section BirationalData

variable {𝒞 : Cone} {d₀ d' : ℕ}

open depthInProof

abbrev depthInProof_3 (𝒞 : Cone) (d₀ d' : ℕ) : depthInProof 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.IsWeightedHomogeneousExpBound (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.expBound v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (y : Pt p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.IsPointInProof y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => t ^ 𝒞.expBound l * y l) (P f) = ev (ResidueGeometry.PrimeFieldClosure p) _ y (P f)

def SubmoduleDepVarsCondition (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d')) :
    Prop :=
  R ∈ submoduleDep p _ _ 1 a' ∧ (∀ v ∈ R.vars, inlInProof_9 c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (polynomialMvPolynomial_9 c).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, arithmeticAbelianHeights_14 g a b a₀ c P x (ρ σ)

def ConePrimeCondition_11 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsWeightedHomogeneousExpBound p g e b P →
      ∀ c : Bool, ∃ R, SubmoduleDepVarsCondition (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def ConePrimeCondition_8 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
    ∀ R R' : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'),
      SubmoduleDepVarsCondition p g a b a' a₀ true P R → SubmoduleDepVarsCondition p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
        (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 1)) * R) =
          ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X (surjectiveIffValuation 0)) * R')

def ConePrimeCondition_7 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (depthInProof_3 𝒞 d₀ d'), SubmoduleDepVarsCondition p g a b a' a₀ true P R →
    ∀ (x : Pt p (depthInProof 𝒞 d₀ d') (ResidueGeometry.PrimeFieldClosure p)) (ρ : Fin d' → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
      (∀ i, aeval x (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (polynomialMvPolynomial_9 true).map (mvPolynomialWittVector_5 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (ResidueGeometry.PrimeFieldClosure p) _ (frameEval true x (ρ σ)) (P f) ≠ 0) →
      ev (ResidueGeometry.PrimeFieldClosure p) _ x R ≠ 0

end BirationalData

section Splitting

open depthInProof

def ConePrimeCondition : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S),
    IsUnit ((aeval x (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        matrixDet_4 ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)) d' h =
          ∏ σ, h.eval (ρ σ)

def DepthCondition_5 : Prop := PrimeCharPCondition_144 → ConePrimeCondition

end Splitting

section depthInProof_21

open depthInProof NumberField Height Module

def NumberFieldLogHeightCondition_5 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def ConePrimeCondition_2 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (mvPolynomialInProof_59 (matrixDet_4 (polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (frameInProof_15 true) (𝒞.Δ α))))).coeff 0) →
    ((polynomialMvPolynomial_9 true).map (mvPolynomialWittVector_5 x)).eval ρ = 0 → 𝒞.IsPointInProof (frameEval true x ρ)

def ConeNumberFieldCondition_8 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.elimAlgebraMap t y) G = 0) → aeval (𝒞.elimAlgebraMap t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.elimAlgebraMap t y) (𝒞.W f)) / d') →
      ∃ ζ : depthInProof 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (mvPolynomialInProof_146 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (mvPolynomialInProof_94 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (surjectiveIffValuation 2) ∧
        (∀ l, Arithmetic.intLogHeight (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, inlInProof_9 true l → Arithmetic.intLogHeight (ζ l) ≤ Arithmetic.intLogHeight (ζ (den true)) + C) ∧
        a' * Arithmetic.intLogHeight (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (surjectiveIffValuation 2) : ℤ) : ℝ)

def ConeConditionCondition_16 : Prop :=
  EvalEqnCondition → MvPolynomialIdealCondition_6 → ConePrimeCondition → ConePrimeCondition_11 → ConePrimeCondition_8 →
    ConePrimeCondition_7 → ConePrimeCondition_2 → ConeNumberFieldCondition_8 → ConeCondition_5 →
    ConeNumberFieldCondition_6 → ConeCondition_10

end depthInProof_21

section depthInProof_23

open depthInProof

def ConePrimeCondition_16 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsWeightedHomogeneousExpBound p g e b P →
    ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (depthInProof 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (mvPolynomialInProof_59 (mvPolynomialInProof_98 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ = 0 →
      ((polynomialMvPolynomial_9 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (mvPolynomialWittVector_5 x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      arithmeticAbelianHeights_14 g a b a₀ c P x ρ = arithmeticAbelianHeights_14 g a b a₀ c P x ρ'

def DepthCondition_6 : Prop := ConePrimeCondition_16 → ConePrimeCondition → ConePrimeCondition_8

def DepthCondition_7 : Prop := ConePrimeCondition_16 → ConePrimeCondition_11

end depthInProof_23

end Arithmetic.AbelianHeights
