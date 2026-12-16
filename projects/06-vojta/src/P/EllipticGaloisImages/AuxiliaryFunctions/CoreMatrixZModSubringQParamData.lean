module
public import P.EllipticGaloisImages.JInvariantRadicals.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev matrixZMod_2 (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev matrixZMod_3 (p : ℕ) := matrixZMod_2 p → ℤ → matrixZMod_2 p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def subringInProof_48 (p : ℕ) [Fact p.Prime] : subringInProof_6 p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def matrixZMod_4 (a : ℤ) (b : ZMod p) (d : ℤ) : matrixZMod_2 p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def finsuppSingle (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (matrixZMod_4 a b d)

noncomputable def iccZMod_3 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ finsuppSingle c ψ a b d

noncomputable def zModFinsuppSingle (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (finsuppSingle c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def zModMatrixZMod (k : Fin 2) (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then matrixZMod_4 (x.1 + 1 : ℕ) x.2 0
      else matrixZMod_4 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def iccZMod (k : Fin 2) (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * finsuppSingle c ψ a b d

noncomputable def qParamIccZMod (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) * qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) *
    iccZMod_3 c ψ m₀ τ₁ τ₂ * Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂)

noncomputable def qParamIccZMod_2 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) * iccZMod_3 c ψ m₀ τ₁ τ₂ *
    Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂ + zModMatrixZMod 0 c ψ τ₁)

noncomputable def modularFormDiscriminant_4 (k : Fin 2) (ψ : matrixZMod_2 p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def corollariesInProof_8 (ψ : matrixZMod_2 p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def icc (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def modularFormDiscriminant_3 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * qParamIccZMod c ψ m₀ τ₁ τ₂ ^ 24 *
    (modularFormDiscriminant_4 0 ψ τ₁ * modularFormDiscriminant_4 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀

def iccZMod_2 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((corollariesInProof_8 ψ : ℤ) + p) - 24 * iccZMod 0 c ψ m₀

def iccZModIcc (k : Fin 2) (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ N₀ : ℕ) : ℤ :=
  24 * iccZMod k c ψ m₀ - N₀ * ((corollariesInProof_8 ψ : ℤ) - p) - p * icc c ψ m₀

noncomputable def mvPowerSeriesSubring (c : matrixZMod_3 p) (ψ : matrixZMod_2 p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (subringInProof_6 p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (subringInProof_48 p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * finsuppSingle c ψ a b d).toNat

noncomputable def zModStdAddChar_2 (F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ) (ψ Y : matrixZMod_2 p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def HasSumMvPowerSeriesCondition (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (subringInProof_6 p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : subringInProof_6 p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def mvPolynomialInProof_27 (c : matrixZMod_3 p) (ψ : matrixZMod_2 p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def univFilter (c : matrixZMod_3 p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : matrixZMod_2 p => ψ.det = t), mvPolynomialInProof_27 c ψ Y.adjugate

structure CoreMatrixZModSubringQParamData (c : matrixZMod_3 p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → subringInProof_6 p) (n : ℕ) (m : matrixZMod_2 p → Fin r → Fin r → subringInProof_6 p)
    (R : matrixZMod_2 p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, SummableExpCondition p A (b i) fun k => β i k
  integerInProof : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : subringInProof_6 p ≃+* subringInProof_6 p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  continuousPlaceEq : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  differentiableOnIdentity_2 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, ZModDetCondition ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : subringInProof_6 p) (G : MvPowerSeries (Fin 2) (subringInProof_6 p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ →
    R ψ τ₁ τ₂ = modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂
  factorialIdentity : ∀ ψ, ψ.det = t → A = (iccZModIcc 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (subringInProof_6 p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * mvPowerSeriesSubring c ψ m₀)

end Corollaries
