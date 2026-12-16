module

public import P.ArtinLFunctions.GaloisRepresentations.IsFrobeniusAt
public import P.ArtinLFunctions.BrauerInduction.ArtinLSeriesCondition
public import P.ArtinLFunctions.ArtinHolomorphy.Coeff
public import P.ArtinLFunctions.ArtinHolomorphy.NumberFieldIsGaloisCondition
public import P.ArtinLFunctions.ExplicitFormula.Matrix
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace ArtinLSeries

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def idealGal (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def idealGalNcard (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ idealGal (L := L) v j, φ x.2) / ((idealGal (L := L) v j).ncard : ℂ)

def idealAbsNorm_4 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  idealGalNcard φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def artinLSeries_6 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, idealAbsNorm_4 φ s vj

def isCyclotomicExtensionGalEquivZMod {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def subgroupGal : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def galInProof_4 (h : subgroupGal K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def subgroupGalGal : subgroupGal K L →* Gal(L/K) where
  toFun := galInProof_4
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def subgroupGal_3 (ψ : Gal(L/K) →* ℂˣ) : subgroupGal K L →* ℂˣ :=
  ψ.comp subgroupGalGal

open scoped Classical in
def IdealIsMaximalCondition_2 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : NumberFieldToFunIdealModulusData K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def InfinitePlaceIsRealCondition (ψ : Gal(L/K) →* ℂˣ) (c : NumberFieldToFunIdealModulusData K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.infinitePlaceIsReal ↔ ψ τ ≠ 1)

def galInProof_3 (φ : Gal(L/K) → ℂ) (h : subgroupGal K L) : ℂ :=
  φ (galInProof_4 h)

def primeDiscr_2 [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, primeLog (ZeroFreeHalfPlane.frobeniusWeight L) σ s pj

end

end ArtinLSeries
