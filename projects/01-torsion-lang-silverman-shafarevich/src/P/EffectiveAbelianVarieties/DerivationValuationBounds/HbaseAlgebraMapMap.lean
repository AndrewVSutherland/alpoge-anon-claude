module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.IsDedekindDomainNeIsIntegral
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.FunctionFieldDim
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.EvalEqZero
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.ValueIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open Arithmetic.AbelianHeights.Neron Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces DualEqOfEqOnOfFieldClosureEqTopTheory

public theorem hbaseAlgebraMapMap : DualDualConditionExpansionData → IntermediateFieldAlgebraicCondition → DerivationValuationCondition → AlgebraMapAdjoinCondition_2 → AddSubmonoidEuclideanSpaceCondition := by
  intro k ofSymmApply hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := isDedekindDomainNeIsIntegral k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] [Field Ω'] [Algebra AlgebraicClosureCarrier Ω'] (l : Ω →ₐ[AlgebraicClosureCarrier] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap AlgebraicClosureCarrier Ω).comp (algebraMap K AlgebraicClosureCarrier)) =
        (algebraMap AlgebraicClosureCarrier Ω').comp (algebraMap K AlgebraicClosureCarrier) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ χ
      ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.pointsInProof (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.freeRingFilterCondition K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).1 χ ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 P χ hP).1).unique this hP
    have := ((k.freeRingFilterCondition K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 P χ hP).1
  have hχ' := ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ χ hχ
  obtain ⟨b', hb', hSubmoduleIdentity_41⟩ := hX K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hψ χ' hχ'
  have hdis : LetIToAlgebraCondition b b' := by
    refine functionFieldDim k.hcoeffHderivFreeRing_2 hreg.1 b b' ?_
    have := letIInProof_22 (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (hSubmoduleIdentity_41 e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, hprodImpl, h₁, h₂, h₃, hform⟩ := evalEqZero k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.hcoeffHderivFreeRing F F).2 ℂ b b').2.2 Φ i₁ i₂ hprodImpl hdis
  have htop := (((k.hcoeffHderivFreeRing F F).2 Φ i₁ i₂).2.1.1 hprodImpl).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[AlgebraicClosureCarrier] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[AlgebraicClosureCarrier] ℂ => f (ψ y)) hl₂
  have push := ((k.freeRingFilterCondition K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.pointsInProof (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).1 χ hχ).unique this hP
  have e₂ : A.pointsInProof (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.freeRingFilterCondition K ℂ A (algebraMapIdentity K)).1 χ' hχ').unique this hR
  have hptImpl := push _ _ h₃
  rw [map_add, e₁, e₂] at hptImpl
  have hsub : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin AlgebraicClosureCarrier (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (hSubmoduleIdentity_41 z)
  refine ⟨_, hptImpl, fun y => hsub (algebraMapMemIntermediateField i₁ i₂ l htop _), fun D hD => ?_⟩
  have linearIndependentInProof_55 : AlgebraicIndependent AlgebraicClosureCarrier (χ' ∘ fun j => (m.coord j : A.functionField)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (ofSymmApply (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (algebraicIndependentIntermediate linearIndependentInProof_55)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have hkill : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap AlgebraicClosureCarrier Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap AlgebraicClosureCarrier Φ c) = algebraMap AlgebraicClosureCarrier ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have hVMemL : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), natDegreeIdentity AlgebraicClosureCarrier φ₁ x₁ = natDegreeIdentity AlgebraicClosureCarrier φ' x' →
      valueImpl φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = valueImpl φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV AlgebraicClosureCarrier Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 hkill).1 φ' x'
  have hNeInProof : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : valueImpl (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        valueImpl (m.coeff : A.functionField) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    valueIdentity_13 _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, valueImpl (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * valueImpl f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => valueIdentity_13 _ _ _ _ _ _ _ hz hz'
  have v₁ : valueImpl (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      valueImpl (m.coeff : A.functionField) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases hform with h | h
  · left
    have := e₁.symm.trans ((hVMemL _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ hNeInProof this
  · right
    have h' : arithmeticAbelianHeights_29 μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = natDegreeIdentity AlgebraicClosureCarrier
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [arithmeticAbelianHeights_29, natDegreeIdentity, neg_mul, neg_smul]
    have := e₁.symm.trans ((hVMemL _ _ _ _ h').trans (e₂ _))
    have v₂ : valueImpl (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -valueImpl (m.coeff : A.functionField) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [valueImpl, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ hNeInProof this

end Arithmetic.AbelianHeights.RelativeForm
