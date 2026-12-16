module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeZero
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AevalNeConst
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.Empty
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

def resultantIffRoots (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem powLeCard_5 {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') (g : ℕ) :
    (resultantIffRoots G g + 1) ^ g ≤ G' g ∧ G (resultantIffRoots G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, hHmonoArithmetic, h9Impl, -⟩ := iterateSuccPos G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (hHmonoArithmetic 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (hHmonoArithmetic 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (hHmonoArithmetic 3 g _ _ (up h0 (by omega)) a2).1
  have a4Impl : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (hHmonoArithmetic 4 g _ _ a3 (up h1 (by omega))).1
  have ackBound_2 : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl a4Impl
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have b1Impl : g + g ≤ G^[1] g := (hHmonoArithmetic 0 g g g h0 h0).1
  have b2Impl : G (g + g) ≤ G^[2] g := (hHmonoArithmetic 1 g (g + g) (g + g) b1Impl b1Impl).2.2.2.2.2
  have c1 : resultantIffRoots G g ≤ G^[28] g := by
    have s1 := (hHmonoArithmetic 25 g _ _ ackBound_2 (up b2Impl (by omega))).1
    have s2 := (hHmonoArithmetic 26 g _ _ s1 (up h0 (by omega))).1
    exact (hHmonoArithmetic 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : resultantIffRoots G g + 1 ≤ G^[29] g := (hHmonoArithmetic 28 g _ _ c1 (up h1 (by omega))).1
  have c3Impl : (resultantIffRoots G g + 1) ^ g ≤ G^[30] g := (hHmonoArithmetic 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have ofNatCond : G (resultantIffRoots G g) ≤ G^[29] g := (hHmonoArithmetic 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have hPowBound_74 : 30 ≤ G^[99] g := le_trans (by norm_num) ((h9Impl g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have hMulIdentity_10 := h.2 g
    simp only [Function.iterate_one, jump] at hMulIdentity_10
    exact (hmono 30 (G^[99] g) g g hPowBound_74 le_rfl).trans hMulIdentity_10
  exact ⟨c3Impl.trans hj, ofNatCond.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem evalNeZero_34 {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! hallImpl
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact hallImpl c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem algebraMapLeTotalDegree {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem evalIdentity_116 {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem existsPoint_4 (S : UltrafilterTendstoTendstoCharZero) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {finiteIndexInProof_14 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.AevalCondition finiteIndexInProof_14 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : MvPolynomialAevalCondition_3 S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.Point S.E, s.SrcCompatAevalIffTgtData w ∧ w finiteIndexInProof_14 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w finiteIndexInProof_14 = 1 := by
    have := h (X (Sum.inr finiteIndexInProof_14) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hρ ⟨finiteIndexInProof_14, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end GConditionCondition_2

open GConditionCondition_2 MvPolynomial Arithmetic.V.EffectiveForm

theorem hsizeHaveI : GConditionCondition_2 := by
  intro G G' hJImpl hT errInProof_16 S g θ hS K₀ _ _ _ _ Z finiteIndexInProof_14 ζ T₀ hZImpl hloc q hq hAevalNeZero_7
  classical
  obtain ⟨hXInProof, homogeneousInProof_4, hind, hsize⟩ := hZImpl
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨linearIndependentInProof_55, hclos, hsz'⟩ := algebraicIndependentEmpty S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, hSubmoduleIdentity_13, hEmptyElim_3⟩ := errInProof_16 (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) linearIndependentInProof_55 hclos
    (fun l => exceptionalInProof (hsz' l) (by omega))
  set D := resultantIffRoots G g with denInProof_12
  have hDiscrEqOne : g + g ≤ D := by simp only [denInProof_12, resultantIffRoots]; omega
  have mDifferentiableAt : G (g + g) ≤ D := by simp only [denInProof_12, resultantIffRoots]; omega
  set aE : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with haE
  have hHsz_4 : aE ≠ 0 := by
    rw [haE, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have hTotalDegreeIdentity_13 : aE.totalDegree ≤ D := ((algebraMapLeTotalDegree _ _).trans hSubmoduleIdentity_13).trans mDifferentiableAt
  have hEvalIdentity_57 : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) aE = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [haE]
    exact evalIdentity_116 c a
  obtain ⟨c₀, hHsz_6, hc₀⟩ := evalNeZero_34 hHsz_4 hTotalDegreeIdentity_13
  have hMulNeZeroDistinct_2 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [hEvalIdentity_57, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨hHsz_6, hMulNeZeroDistinct_2⟩
  choose w hAlgOfSizeEqHsize submoduleSpanInProof_57 using fun c => hEmptyElim_3 D (cc c) hDiscrEqOne (hcc c).1 (hcc c).2
  choose s hs hw1 hwTImpl using fun c => existsPoint_4 S (Ω := Ω) hXInProof (submoduleSpanInProof_57 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    exceptionalInProof (exceptionalGtX (hAlgOfSizeEqHsize (e j) l)) (powLeCard_5 hJImpl g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (powLeCard_5 hJImpl g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, hHPdeg_3, hHPdeg_2⟩ := aevalNeConst S hS hXInProof homogeneousInProof_4 hloc hq hAevalNeZero_7 X
  obtain ⟨H, hH0, coeffInProof_60, hHsizeHPdeg⟩ := aevalNeZero_32 hJImpl.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg hHPdeg_3
  have hTotalDegreeEqBy : (H * aE).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : aE.totalDegree ≤ G (g + g) := (algebraMapLeTotalDegree (Int.castRingHom S.E) a).trans hSubmoduleIdentity_13
    have hDe : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, hComputableGt, hc⟩ := evalNeZero_34 (mul_ne_zero hH0 hHsz_4) hTotalDegreeEqBy
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [hEvalIdentity_57, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (hComputableGt i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (hComputableGt i)⟩ with hc'
  have hMaxEqLeMaxLeft : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have unitInProof_2 : (S.arithmeticActionImpl τ (s c')).SrcCompatAevalIffTgtData fun l => τ (w c' l) := S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' finiteIndexInProof_14) = 1 := by rw [hw1, map_one]
  have hspImpl : Z.Specialises S.E (S.arithmeticActionImpl τ (s c')) := by
    have : S.arithmeticActionImpl τ (s c') ∈ S.supportMatrix Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : MvPolynomialAevalCondition_3 S.E ζ fun l => τ (w c' l) := (LogForms.Point.aevalEqZero_5 homogeneousInProof_4 unitInProof_2 hXInProof.2.1 hτ1).1 hspImpl
  have hAevalDistinct_59 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [hwTImpl, hMaxEqLeMaxLeft, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact hHPdeg_2 _ _ unitInProof_2 hτ1 (hHsizeHPdeg S.E _ hspec hAevalDistinct_59)

end Corollaries.LogCotangent
