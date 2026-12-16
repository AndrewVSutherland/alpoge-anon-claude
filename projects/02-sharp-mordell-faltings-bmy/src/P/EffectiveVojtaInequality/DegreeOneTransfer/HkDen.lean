module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.V (derivationInProof_2)

theorem hkDen_4 : ArithmeticVariantsCondition_50 := by
  intro hSA hAddLeZ_2 primeCondition_23 hESImpl d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s hZeroGe_2 F _ _ c x p _ ϕ hprodImpl hdegImpl hmonImpl hrange hτ hs
    hkill h0 hj mvPolynomialInProof_1019 => ?_⟩
  have hfunImpl : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2))
      (mvPolynomialInProof_28 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => aevalIdentity p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2))
        (mvPolynomialInProof_28 (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, primeCondition_23.1, primeCondition_23.2, funext fun l => primeCondition_23.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [hfunImpl] at mvPolynomialInProof_1019
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s hZeroGe_2 hdegImpl hmonImpl hrange hτ hs hkill h0 hj
    (fun q => ϕ q.2 (x q.1)) mvPolynomialInProof_1019
  by_contra hPrimeNatAbs
  refine hAddLeZ_2 F d p ϕ _ hprodImpl hPrimeNatAbs i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← hESImpl]
  exact hi

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
