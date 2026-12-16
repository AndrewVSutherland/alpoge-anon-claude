module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinsuppMembership
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.GenGenIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamNeAlgebraicIndependent
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.QuotOfSizeFinsuppMembership
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ExistsCardGen
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial3
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveVojtaInequality.SizeCalculusRules.GenEqAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.Frames2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField Height Module MvPolynomial AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm

private theorem isAlgebraicIntermediateField_13 {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : AlgOfSize e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨mNePolynomial, hp0, hpx⟩ := SizeCalculus.SumAlgEquivComapDomainInlSumElimTheory.isAlgebraicIntermediateField hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨mNePolynomial.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem aevalIdentity_136 {K F σ : Type} [Field K] [Field F] (z : PointImpl K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.padicValIntIdentity a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.addNePadicValRat hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.algebraMapInProof_2 hp.1 (hx i), hp.2]⟩

private theorem boundedDegree_9 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (boundedDegree_2 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := h3 b
  exact ⟨H, hH0, (boundedDegree_2 _ ℤ _ _ H H).1 h boundedDegree_138, hHt⟩

open Classical in
private def toAffinePoint_8 {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def cardInProof_69 {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem aevalEqSum_5 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (toAffinePoint_8 W b) = cardInProof_69 W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [toAffinePoint_8, cardInProof_69]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [toAffinePoint_8, cardInProof_69, h]

private theorem cardIdentity_152 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    cardInProof_69 W W = cardInProof_20 W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [cardInProof_69, cardInProof_20]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [cardInProof_69, cardInProof_20, corollariesLogCotangent_2, h]

private theorem aevalIdentity_314 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (imLmEqReLm W) Q : gen W) : C) = aeval (cardInProof_20 W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, imLmEqReLm]

private theorem aevalIdentity_736 {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (toAffinePoint_8 W) Q) = aeval (cardInProof_69 W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => aevalEqSum_5 W x b)

private theorem aevalIdentity_717 {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (toAffinePoint_8 W) Q) = ((aeval (imLmEqReLm W) Q : gen W) : C) := by
  rw [aevalIdentity_736, cardIdentity_152, aevalIdentity_314]

private theorem valueEqZero_300 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [PointImpl.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem quotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  exact ⟨a, b, (boundedDegree_2 _ ℤ _ _ a a).1 h ha, (boundedDegree_2 _ ℤ _ _ b b).1 h hb, hb0Impl, hab⟩

private theorem algOfSize_8 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g w x) : AlgOfSize g' w x := by
  obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := hx
  exact ⟨H, hH0, (boundedDegree_2 _ ℤ _ _ H H).1 h boundedDegree_138, hHt⟩

theorem inrLeLog {G : ℕ → ℕ} (filterInProof_55 : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (S : UltrafilterTendstoTendstoCharZero) (g : ℕ)
    (θ : S.k) (hS : S.GenCardCondition g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (hlam : ∀ i, Exceptional g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i)
    (hstat : ∀ D, DerivationIntegralIdentityCondition w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => finsuppMembership θ lam y t)
    (heightLeFinrank : ∀ i, AlgOfSize m (fun t : T₀ => finsuppMembership θ lam y t) (finsuppMembership θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, Bounded (G^[90] m) h ∧
      aeval (finsuppMembership θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises (finsuppMembership θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, GCondition_3 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, hHmonoArithmetic, -⟩ := iterateSuccPos G filterInProof_55
  obtain ⟨hL, -, hPW, -, -, -, -, hdropHyp, logHeightInProof_9⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := finsuppMembership θ lam y with hWdef
  have hm2Impl : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (filterInProof_55.2 m)
  set m₁ := G m with hmonoInProof_5
  have cardExpIdentity : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have hHomogeneous_3 : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, AlgOfSize m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, hH0, boundedDegree_138, hHt⟩ := heightLeFinrank i
    exact ⟨H, hH0, (boundedDegree_2 _ ℤ _ _ H H).1 (by omega) boundedDegree_138, hHt⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => isAlgebraicIntermediateField_13 hind (heightLeFinrank i)
  obtain ⟨aevalEqPolynomial, hSpanGtWithLp⟩ := isIntegralDistinct_2 W T₀ hind halg
  set P := rootSharpMordellConjecture_2 W aevalEqPolynomial with hPdef
  have logHeightInProof_8 : AlgebraicIndependentAlgOfSize (G m₁) P (cardInProof_19 T₀) := genGenIdentity hL filterInProof_55 W T₀ aevalEqPolynomial m₁ cardExpIdentity hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, hJ0Impl, hAlgebraicIndependentIdentity⟩ := lamNeAlgebraicIndependent S g θ hθ C N p n o y lam w hy hstat T₀ hT₀ hind halg aevalEqPolynomial j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial (J s) with hfdefImpl
  obtain ⟨hQf, argInProof_12⟩ := quotOfSizeFinsuppMembership_2 hL filterInProof_55 S g θ hS hθ C N p n o y lam hlam
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ hHomogeneous_3 cardExpIdentity T₀ hind hsz₁ aevalEqPolynomial hSpanGtWithLp j₀ (J 0) hJ0Impl
  obtain ⟨B, hHBcardLam, hBcard, hB, hIdealIdentity_39, hOverBound⟩ := existsCardGen hL filterInProof_55 S g θ hS hθ C N p n o y lam w hlam hy m₁ hHomogeneous_3
    cardExpIdentity T₀ hind hsz₁ aevalEqPolynomial hSpanGtWithLp j₀ J
  set g₂ := G^[20] m₁ with hmonoInProof_2
  set g' := 2 * G g₂ with hpdegInProof
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have hHmono_12 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have hSubgroupIdentity_4 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have hHzint : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have hPowEqPowBound : G g₂ ≤ g' := by omega
  have hHmono_6 : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have hG1Impl : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (filterInProof_55.2 b)
  have hPowEqHmono_4 : 2 ≤ g' := by have := hG1Impl g₂; omega
  obtain ⟨pp, q, hpq, hHt⟩ := hdropHyp g₂ P (cardInProof_19 T₀) f (boundedDegree_9 hHmono_12 logHeightInProof_8) hAlgebraicIndependentIdentity fun i => hQf (J i)
  have hCardEqBy_125 : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact hBcard.trans (hHzint.trans hPowEqPowBound)
  obtain ⟨hCard_12, hCard_13, hLinearIndependentGt⟩ := logHeightInProof_9 g' P (cardInProof_19 T₀) B (fun β => β.1)
    (boundedDegree_9 (hHmono_12.trans (hHzint.trans hPowEqPowBound)) logHeightInProof_8) hSpanGtWithLp hCardEqBy_125
    (fun β i => quotOfSize (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin T₀.card, y := P.x ∘ cardInProof_19 T₀, indep := logHeightInProof_8.2.1 }
  set g₃ := G^[4] g' with hmonoInProof_3
  set 𝒢 : Finset P.K := hCard_12 ∪ hHBcardLam ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with univImage_49
  have rEqZero : f 0 ≠ 0 := hJ0Impl
  have valuationCondition_94 : Field.FormsNcardCondition g₃ E.y 𝒢 := by
    have hHmono_3 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((hCard_12.card + hHBcardLam.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have hCardIdentity_101 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : hCard_12.card ≤ G^[1] g' := hCard_13.1
      have hb : hHBcardLam.card ≤ G^[1] g' := hIdealIdentity_39.1.trans (hHzint.trans (hPowEqPowBound.trans hHmono_6))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (hHzint.trans (hPowEqPowBound.trans (hHmono_6.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (hHmonoArithmetic 1 g' _ _ ha hb).1
      have s2 := (hHmonoArithmetic 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := hG1Impl (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have s3Impl := (hHmonoArithmetic 3 g' _ _ s2 h3).1
      exact hc1.trans s3Impl
    · intro t ht
      rw [univImage_49] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact algOfSize_8 hHmono_3 (hCard_13.2 t ht)
          · exact algOfSize_8 ((hHzint.trans (hPowEqPowBound.trans hHmono_6)).trans hHmono_3) (hIdealIdentity_39.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact algOfSize_8 ((hHzint.trans (hPowEqPowBound.trans hHmono_6)).trans hHmono_3) (argInProof_12 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (argInProof_12 (J 0)) (argInProof_12 (J 0))).2.2.2.1)
        exact algOfSize_8 ((hPowEqPowBound.trans hHmono_6).trans hHmono_3) h
  have hfam : E.FamImpl g₃ P.x := by
    have hHmono_9 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (hHmono_12.trans (hHzint.trans (hPowEqPowBound.trans
      (hle 0 4 g' (by norm_num)))))
    have hG3 : G m₁ ≤ g₃ := hHmono_12.trans (hHzint.trans (hPowEqPowBound.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => algOfSize_8 hG3 (logHeightInProof_8.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans hHmono_9)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans hHmono_9
  obtain ⟨h₁, hb₁, hHmono_28, hptImpl⟩ := hPW E g₃ (Fin (P.M + 1)) P.x 𝒢 hfam P.hIntermediateFieldEqTop valuationCondition_94
  obtain ⟨tgtInProof, hQb, hHmono_17, hExpIdentityIdentity_3⟩ := aevalNeZero_18 filterInProof_55 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (cardInProof_19 T₀) tgtInProof
    with algebraMapInProof_191
  refine ⟨bind₁ (toAffinePoint_8 W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have hPowIdentity_515 : g₂ = G^[21] m := it 20 1
    have hIterateSuccApplyIdentity_2 : G g₂ = G^[22] m := by rw [hPowIdentity_515, ← Function.iterate_succ_apply' G]
    have hPowEqBy_679 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (hHmonoArithmetic 22 m (G g₂) (G g₂) hIterateSuccApplyIdentity_2.le hIterateSuccApplyIdentity_2.le).1
      rw [hpdegInProof]; omega
    have hPowIdentity_549 : G g' ≤ G^[24] m := (hHmonoArithmetic 23 m g' g' hPowEqBy_679 hPowEqBy_679).2.2.2.2.2
    have hPowEqHmono_10 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl hPowEqBy_679).trans (it 4 23).le
    have hPowIdentity_686 : G g₃ ≤ G^[28] m := (hHmonoArithmetic 27 m g₃ g₃ hPowEqHmono_10 hPowEqHmono_10).2.2.2.2.2
    have hcmImpl : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have hleInProof : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans hcmImpl
      have := (hHmonoArithmetic 24 m _ _ hPowIdentity_549 hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := hIterateSuccApplyIdentity_2.le.trans (hle 22 28 m (by norm_num))
    have hb1 : Bounded (G^[28] m) h₁ := (boundedDegree_2 _ ℤ _ _ h₁ h₁).1 hPowIdentity_686 hb₁
    have hb2 : Bounded (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (boundedDegree_2 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (boundedDegree_2 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have coeffInProof_53 : Bounded (G^[28] m) (rename (τ := Fin (P.M + 1)) (cardInProof_19 T₀) tgtInProof) :=
      (boundedDegree_2 _ _ _ 0 tgtInProof tgtInProof).2.2.2.2.2.2.2.2.2.1 ((boundedDegree_2 _ ℤ _ _ tgtInProof tgtInProof).1 hleInProof hQb) _
    have hprodImpl : Bounded (G^[28] m + G^[28] m + G^[28] m) h' :=
      (boundedDegree_2 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((boundedDegree_2 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) coeffInProof_53
    have hcp : ∀ b, Bounded 1 (toAffinePoint_8 W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (boundedDegree_2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [toAffinePoint_8] using h1
      | succ b =>
        simp only [toAffinePoint_8, Fin.cons_succ]
        split_ifs
        · have h1 := (boundedDegree_2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (boundedDegree_2 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have hbind := (boundedDegree_2 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 hprodImpl (toAffinePoint_8 W) hcp
    refine (boundedDegree_2 _ ℤ _ _ (bind₁ (toAffinePoint_8 W) h') (bind₁ (toAffinePoint_8 W) h')).1 ?_ hbind
    have s1 := (hHmonoArithmetic 28 m _ _ le_rfl le_rfl).1
    have s2 := (hHmonoArithmetic 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have s3Impl := (hHmonoArithmetic 30 m _ _ s2 s2).1
    rw [mul_one]
    exact s3Impl.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [algebraMapInProof_191, map_mul]
      refine mul_ne_zero (mul_ne_zero hHmono_28 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq rEqZero
      · exact fun h0 => hExpIdentityIdentity_3 (P.x ∘ cardInProof_19 T₀) logHeightInProof_8.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((aevalIdentity_717 W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := cardInProof_69 W x with truncateInProof_7
    have hspec : Specialises P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (toAffinePoint_8 W) Q) = 0 :=
        (aevalIdentity_717 W Q).trans (by rw [show (aeval (imLmEqReLm W) Q : gen W) = 0 from hQ]; rfl)
      exact (aevalIdentity_736 W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((aevalIdentity_736 W x h').trans h0)
    simp only [algebraMapInProof_191, map_mul] at hxh
    have hh1Impl : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have hh2Impl : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have hAevalNeRightNeZeroOfMul_2 : aeval x' (rename (τ := Fin (P.M + 1)) (cardInProof_19 T₀) tgtInProof) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, hHbmax, hzx⟩ := hptImpl F x' hspec hh1Impl
    have hzAImpl : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have hzval : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have hExceptionalIdentity : ¬ Exceptional (G g') (x' ∘ cardInProof_19 T₀) :=
      hHmono_17 (x' ∘ cardInProof_19 T₀) fun h0 => hAevalNeRightNeZeroOfMul_2 ((aeval_rename _ _ _).trans h0)
    have hexc : ∀ e ≤ G g', ¬ Exceptional e (x' ∘ cardInProof_19 T₀) := fun e he ⟨H, hH0, boundedDegree_138, hHt⟩ =>
      hExceptionalIdentity ⟨H, hH0, (boundedDegree_2 _ ℤ _ _ H H).1 he boundedDegree_138, hHt⟩
    have hzT : (fun i => z.val (P.x (cardInProof_19 T₀ i))) = x' ∘ cardInProof_19 T₀ := funext fun i => (hzx _).2
    have hExceptionalEqBy_2 : ¬ Exceptional (G g') (fun i => z.val (P.x (cardInProof_19 T₀ i))) := by
      have e : (fun i => z.val (P.x (cardInProof_19 T₀ i))) = x' ∘ cardInProof_19 T₀ := funext fun i => (hzx _).2
      rw [e]; exact hExceptionalIdentity
    have hIsUnitEqIsUnitIffNeZero_2 := (hLinearIndependentGt F z fun t ht => hHbmax t (by
      rw [univImage_49]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left hExceptionalEqBy_2
    have hHspecIdentity := (hHt F x' hspec).resolve_left (hexc _ (hmono 1 1 _ _ le_rfl (hHzint.trans hPowEqPowBound)))
    have hfA : ∀ s, f s ∈ z.A := fun s => hHbmax _ (by
      rw [univImage_49]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have hZeroLeLogHeight_2 : f 0 ∈ z.A := hfA 0
    have hMemUnionRightIdentity_4 : (f 0)⁻¹ ∈ z.A := hHbmax _ (by rw [univImage_49]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hHmono_4 : z.val (f 0) ≠ 0 := (CorollariesLogCotangentCondition_19.eqOrNeInvZeroEq z hZeroLeLogHeight_2 hMemUnionRightIdentity_4 rEqZero).1
    have hint : ∀ v ∉ T, ∃ j, GCondition_3 S.ω.Λ v fun l => z.val (valuationIdentity_4 S θ lam y j l) := by
      intro v hvImpl
      obtain ⟨j, hj⟩ := hTi v hvImpl
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases hPolynomialGtAlgebraMap : W (some (.inr (j, l))) = 0
      · have hp0 : valuationIdentity_4 S θ lam y j l = 0 := Subtype.ext hPolynomialGtAlgebraMap
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using hPolynomialGtAlgebraMap)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact valueEqZero_300 z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : valuationIdentity_4 S θ lam y j l = imLmEqReLm W b := Subtype.ext (by simp [b, imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, hPolynomialGtAlgebraMap]; rfl)
        have hvImpl : z.val (valuationIdentity_4 S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [hvImpl]
        simp [truncateInProof_7, b, cardInProof_69, hPolynomialGtAlgebraMap]
    obtain ⟨a, b, hRankLtAleph0IffIdentity⟩ := hOverBound F z (fun t ht => hHbmax t (by
      rw [univImage_49]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) hzAImpl ⟨0, hHmono_4⟩ T hint
    have hLogHeightIdentity_17 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := hHspecIdentity
    have hsecImpl : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using hh2Impl
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := aevalIdentity_136 z P.x hzAImpl (pp s)
          have h2 := aevalIdentity_136 z P.x hzAImpl (pp 0)
          rw [hzval] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.algebraMapInProof_2 h1.1 hZeroLeLogHeight_2, z.algebraMapInProof_2 h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have hsmImpl : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [hsmImpl, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 hHmono_4)]
    have hResEqCard : infinitePlaceMult (fun β : B => z.val ((rootSharpMordellConjecture_2 W aevalEqPolynomial).matrixDet (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := hIsUnitEqIsUnitIffNeZero_2 a b
      rw [hzval] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set rangeInProof_4 := logHeight fun s => z.val (f s)
    set frameInProof := infinitePlaceMult (fun β : B => z.val ((rootSharpMordellConjecture_2 W aevalEqPolynomial).matrixDet (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with hAEqAdd
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with finrankInProof_37
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with finrankInProof_38
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with vecMulVecInProof_2
    have hLogHeightIdentity_18 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := hLogHeightIdentity_17
    have hLogHeightIdentity_20 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ rangeInProof_4 := hsecImpl
    have hRangeIdentity_46 : rangeInProof_4 ≤ frameInProof + ST + c1 := hRankLtAleph0IffIdentity
    have hFrameIdentity_27 : frameInProof ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := hResEqCard
    have hA0Impl : 0 ≤ A := Nat.cast_nonneg _
    have hLogHeightNonnegIdentity_3 : 0 ≤ Hx := logHeight_nonneg _
    have hSumNonnegIdentity_10 : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
    have hC1Nonneg : 0 ≤ c1 := Nat.cast_nonneg _
    have hC2Nonneg : 0 ≤ c2 := Nat.cast_nonneg _
    have hMulMemIdentity : (g' : ℝ) = 2 * A := by simp [hpdegInProof, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [hMulMemIdentity, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      hLogHeightIdentity_18.trans (mul_le_mul_of_nonneg_left (by linarith [hLogHeightIdentity_20, hRangeIdentity_46, hFrameIdentity_27]) hA0Impl)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε hLogHeightNonnegIdentity_3
    have hAevalIdentity_5 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have hcoord : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases hPolynomialGtAlgebraMap : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using hPolynomialGtAlgebraMap)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact hLogHeightNonnegIdentity_3
      · have h := LastSumUnivCastSuccTheory.logHeightCons (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, hPolynomialGtAlgebraMap, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with hLogIdentity_4
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => hcoord i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hIterateSuccApplyIdentity_2 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have hCardIdentity_14 : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (hHmonoArithmetic 22 m _ _ hIterateSuccApplyIdentity_2.le hIterateSuccApplyIdentity_2.le).1
      omega
    have hExpBound_11 : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have hPowIdentity_738 : K * (2 * G g₂) ≤ G^[24] m := (hHmonoArithmetic 23 m _ _ hExpBound_11 hCardIdentity_14).2.1
    have valuationEqOne_17 : K * (2 * G g₂) ≤ G^[90] m := hPowIdentity_738.trans (hle 24 90 m (by norm_num))
    have hFinrankBound_6 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set bbImpl := m + finrank ℚ F with hbbImpl
      have hmb : m ≤ bbImpl := by rw [hbbImpl]; exact Nat.le_add_right _ _
      have hFinrankEqLeAddLeft : finrank ℚ F ≤ bbImpl := by rw [hbbImpl]; exact Nat.le_add_left _ _
      have colIdentityMemValuationSubring : K * (2 * G g₂) ≤ G^[24] bbImpl := hPowIdentity_738.trans (hmono 24 24 m bbImpl le_rfl hmb)
      have hBBound_16 : g' ≤ G^[23] bbImpl := (by rw [hpdegInProof]; exact hCardIdentity_14 : g' ≤ G^[23] m).trans (hmono 23 23 m bbImpl le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] bbImpl := fun i => hmono 0 i _ _ (Nat.zero_le _) hFinrankEqLeAddLeft
      have s := (hHmonoArithmetic 23 bbImpl _ _ hBBound_16 (hdb 23)).1
      have hFinrankIdentity_60 : G (g' + finrank ℚ F) ≤ G^[25] bbImpl := (hHmonoArithmetic 24 bbImpl _ _ s s).2.2.2.2.2
      have hPowEqHmono_8 : m₁ ≤ G^[1] bbImpl := hmono 1 1 m bbImpl le_rfl hmb
      have s' := (hHmonoArithmetic 1 bbImpl _ _ hPowEqHmono_8 (hdb 1)).1
      have hFinrankIdentity_71 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] bbImpl :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 bbImpl).symm.le
      have t1 := (hHmonoArithmetic 25 bbImpl _ _ (hdb 25) hFinrankIdentity_60).1
      have t2 := (hHmonoArithmetic 26 bbImpl _ _ t1 (hFinrankIdentity_71.trans (hle 22 26 bbImpl (by norm_num)))).1
      have t3Impl := (hHmonoArithmetic 27 bbImpl _ _ (colIdentityMemValuationSubring.trans (hle 24 27 bbImpl (by norm_num))) t2).2.1
      exact t3Impl.trans (hle 28 90 bbImpl (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [hAEqAdd]; exact_mod_cast valuationEqOne_17
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [hAEqAdd, finrankInProof_37, finrankInProof_38, vecMulVecInProof_2]; exact_mod_cast hFinrankBound_6
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left hAevalIdentity_5 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 hSumNonnegIdentity_10
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg hd0Impl hC1Nonneg) (sub_nonneg.2 hD1)
          have hidImpl : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [hidImpl]; linarith
        have e3Impl : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have e4 : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end Corollaries.LogCotangent.GPointConditionCondition
