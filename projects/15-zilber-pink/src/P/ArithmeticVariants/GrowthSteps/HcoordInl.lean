import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition5
import P.ArithmeticVariants.GrowthSteps.DomainGtForm
import P.ArithmeticVariants.GrowthSteps.InlUniv

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.RelativeForm (EtalePointTangentFrames)
open TrivSqZeroExt

private theorem evalIdentity_257 {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem evalIdentity_284 {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, evalIdentity_257, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem evalDerivationIdentity_2 {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalDerivation c t θ P).fst = evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  FinsetProdPowSubTheory.elimIdentity (fstHom F F F).toRingHom c t θ P

private theorem sumIdentity_237 {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem polynomialIdentity_80 {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem evalDerivationEqElim {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalDerivation c t θ P).snd = ∑ k, (Sum.elim c t k).snd * evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalDerivation (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (derivationInProof_2 c t a).fst = derivationInProof_2 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [derivationInProof_2, coe_eval₂Hom, evalIdentity_257, hfst]; rfl
  have hB : ∀ a, (derivationInProof_2 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * derivationInProof_2 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [derivationInProof_2, coe_eval₂Hom, evalIdentity_284, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalDerivation, sumIdentity_237, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [evalDerivation, polynomialIdentity_80, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem derivationEqAeval_2 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [derivationInProof_2, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [derivationInProof_2, subst] at hp ⊢ <;> rw [hp]

private theorem derivationEqAeval_6 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (derivationInProof_2 (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [derivationInProof_2, coe_eval₂Hom, evalIdentity_284, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← FinsetProdPowSubTheory.pderivIdentity_5, ← derivationEqAeval_2]
  simp [derivationInProof_2]

private theorem aevalIdentity_44 {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = derivationInProof_2 c y (pderiv (.inr m) P) := by
  rw [← FinsetProdPowSubTheory.pderivIdentity_5, ← derivationEqAeval_2]
  rfl

theorem hcoordInl : ArithmeticVariantsCondition_67 := by
  intro hJImpl F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj isIntegralInProof_181 hreg hcoord hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨hPolynomialGtAlgebraMap, hW', hNeInProof⟩ := hreg
  set δ := -(∑ k, z k * evalDerivation c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    evalDerivation c t ϑ (Polynomial.derivative 𝒮.W)
  set explicitBounds_8 : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (explicitBounds_8 k).fst) = t := by funext k; simp [explicitBounds_8]
  have e3Impl : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ P).fst = evalDerivation c t ϑ P := fun P => by
    rw [evalDerivationIdentity_2, e1, e2, e3Impl]
  have hsnd : ∀ P, (evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ P).snd = 𝒮.valuationIdentity_5 c t ϑ z P := fun P => by
    have e4 : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) explicitBounds_8 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, explicitBounds_8, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [evalDerivationEqElim, e1, e2, e3Impl]
    simp only [e4, FieldCharZeroCharZeroData.valuationIdentity_5, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : evalDerivation c t ϑ 𝒮.B ≠ 0 := fun h => hNeInProof l (by simp [FieldCharZeroCharZeroData.coordImpl, h])
  have hA0Impl : evalDerivation c t ϑ (𝒮.A l) ≠ 0 := fun h => hNeInProof l (by simp [FieldCharZeroCharZeroData.coordImpl, h])
  have hW : evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact hPolynomialGtAlgebraMap
    · rw [hsnd]; simp only [FieldCharZeroCharZeroData.valuationIdentity_5, snd_zero]; field_simp; ring
  have hBuImpl : IsUnit (evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨hAevalIdentity_6, transcendentalAlgebraMap_9⟩ := hyp _ explicitBounds_8 θ hW hBuImpl
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ (𝒮.A m) *
    Ring.inverse (evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ 𝒮.B)
  have hSubmoduleDepMembership : ∀ m, Y m * evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ 𝒮.B = evalDerivation (algebraMap F _ ∘ c) explicitBounds_8 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ hBuImpl
  have hHahnSeriesIdentity : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (hSubmoduleDepMembership m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hcoord]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have hOneIdentity_12 : ∀ m, x m * 𝒮.valuationIdentity_5 c t ϑ z 𝒮.B + u m * evalDerivation c t ϑ 𝒮.B = 𝒮.valuationIdentity_5 c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hSubmoduleDepMembership m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, hHahnSeriesIdentity] at h
    exact h
  have hYEqInl : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [hHahnSeriesIdentity]) (by simp [u])
  have hTuImpl : ∀ i' ∉ Finset.univ.map (vEqAlgebraicIndependent 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (matrixCard 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (hAevalIdentity_6 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change derivationInProof_2 _ Y _ = 0 at h
    rw [hYEqInl] at h
    have h2 : derivationInProof_2 (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (matrixCard 𝓛 i') = 0 := by
      rw [← h]
      simp only [derivationInProof_2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← derivationEqAeval_6, h2, snd_zero]
  have sumCondition_5 : ∀ i' ∉ Finset.univ.map (vEqAlgebraicIndependent 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (matrixCard 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [vEqAlgebraicIndependent] using h)
      rw [show matrixCard 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        EtaleVarsRenameTheory.elimIdentity_9, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aevalIdentity_44]
      rw [← (isIntegralInProof_181.cInProof i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show matrixCard 𝓛 (.inr k) = 𝓛.ρ k from rfl, aevalIdentity_44]
      rw [← (isIntegralInProof_181.cInProof i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (hJImpl F σ r 𝓛 c₀ x V A isIntegralInProof_181).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := transcendentalAlgebraMap_9 i'
      change Y _ = explicitBounds_8 i' at h
      simp only [Pi.sub_apply, u, h, explicitBounds_8, snd_add, snd_inl, snd_inr, zero_add]
      simp [vEqAlgebraicIndependent, isIntegralInProof_181.existsSubmoduleSpan, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hTuImpl i' hi', sumCondition_5 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = evalDerivation c t ϑ (𝒮.A l) / evalDerivation c t ϑ 𝒮.B := by rw [← hcoord]; rfl
  have h2 := hOneIdentity_12 l
  rw [← hul, hxl] at *
  simp only [FieldCharZeroCharZeroData.valuationIdentity_9]
  field_simp at h2 ⊢
  linear_combination -h2

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
