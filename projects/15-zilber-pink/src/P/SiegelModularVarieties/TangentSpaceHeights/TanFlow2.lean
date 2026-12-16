import P.SiegelModularVarieties.TangentSpaceHeights.TanFlow
import P.SiegelModularVarieties.TangentSpaceHeights.NoneLogHeight
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open Matrix Complex SiegelModularVarieties Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem isAlgebraicInProof_51 {k G : Type} [Field k] [NumberField k] [Field G] (K : Subfield G) (φ : k →+* G) (a : k) :
    IsAlgebraic K (φ a) := by
  haveI : CharZero G := (RingHom.charZero_iff φ.injective).1 inferInstance
  exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algHom φ.toRatAlgHom).tower_top K

theorem tendstoIff_6 {S : UltrafilterNumberFieldPosGermData} {z : dEqAdd S} :
    toFunInvFun_3 S z ∈ S.o ↔ Tendsto (fun m => @decreasingByInProof _ (S.existsNumberFieldFinrank m) (z m) / S.h m) S.𝒰 (𝓝 0) := tendstoIff_4
theorem ofForallDivLeIffMem {S : UltrafilterNumberFieldPosGermData} {z : dEqAdd S} {C : ℝ} (h : ∀ m, @decreasingByInProof _ (S.existsNumberFieldFinrank m) (z m) ≤ C * S.h m) : toFunInvFun_3 S z ∈ S.idealMvPowerSeries :=
  ⟨z, C, rfl, .of_forall fun m => (div_le_iff₀ (S.pos m)).2 (h m)⟩

theorem hbmImpl (good : SubMembershipValuationCondition) (submoduleInProof_8 : MBImpl) (par : SubringContainsSpecialLinear_3) (aevalIdentity_3 : PolynomialInjOnCondition) : SubmoduleFieldCondition_2 := by
  classical
  intro h0 sz u1 tanInProof flow supportMemIdeal expEqSum tan redInProof_8 algebraicIndependentIdentity _ g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (sz g) (tan g)) (PrimesPminLogPminData.depGt (PrimesPminLogPminData.depGt (redInProof_8 g) (good g))
    (show PrimesPminLogPminData fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨CsImpl, sz⟩, tan⟩, ⟨redInProof_8, c, 𝒯, hg⟩, h4⟩ r 𝔲 D E _ V hV
  suffices H : ∀ θ, ∃ C : ℝ, ∀ p : RangeIsAlgClosedCondition D E V θ, ht p.y ≤ C * (logDiscr_2 p.k + p.t + Module.finrank ℚ p.k) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun T hT k k₁ _ _ y t a1 a2 a3 a4Impl ⟨s, c, b1Impl, b2Impl, b3Impl⟩ ackBound_2 ackBound_3 => ?_⟩
    choose c' hc' using ((submoduleInProof_8 g r M _ 𝒯 hg).off T a4Impl.1).2
    obtain ⟨p1, p2, p3Impl⟩ := logDiscrNonneg k ackBound_3
    refine (hC (s, fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, {j | OptimalSubvarieties.co M T j = 0})
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, b1Impl, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg b2Impl, if_neg ((b3Impl μ hμ).trans_ne b2Impl), b3Impl μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  choose p hp using fun m : ℕ => not_forall.1 (not_exists.1 hn ((m : ℝ) + 1))
  clear hn
  have q3Impl := fun m => logDiscrNonneg _ (p m).wt
  have q0 : ∀ m, 0 < logDiscr_2 (p m).k + (p m).t + Module.finrank ℚ (p m).k := fun m => by
    linarith [(q3Impl m).1, (q3Impl m).2.1, (q3Impl m).2.2]
  have aevalLeMul := fun a C a0 ha => tendstoGtHyperfilter (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : UltrafilterNumberFieldPosGermData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).existsNumberFieldFinrank, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    aevalLeMul _ 1 (fun m => add_nonneg (q3Impl m).1 (q3Impl m).2.2.le) fun m => by linarith [(q3Impl m).2.1]⟩
  obtain ⟨k₀, k₁, u1, primrecGtUnpair, wittVector, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := aevalIdentity_3 r 𝔲 s (p 0).bij
  obtain ⟨e₂, 𝒢, he₂, h𝒢⟩ := par g r M 𝔲 D E V c₀ hV
  have pp : ∀ χ, PpImpl 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ detEqUniv g r := fun m => (p m).pts.1
  have ikImpl := fun m c => genIdentityMemK (fun e => (redInProof_8 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => spanBoundIdentity (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : elimAddCases g r M ⊕ (PrimrecConstCondition r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = genIdentity c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, ikImpl m c₀ j⟩, fun _ _ => rfl⟩
  have inlEqPow : ∀ o c m, (z (.inl (o, c)) m : ℂ) = OptimalSubvarieties.co M (p m).T (o, c) / OptimalSubvarieties.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, genIdentity, Sum.elim_inl]
  have elimMvPolynomial : ∀ c m, (z (.inl (none, c)) m : ℂ) = matrixIdentity_3 M (c₀ none) (rankLeMinpoly (p m).T) c := fun c m => by
    rw [inlEqPow, cn, cn, matrixIdentity_3]
  have injectiveIdentity : ∀ c, toFunInvFun_3 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendstoIff_6.2 (aevalLeMul (fun m => decreasingByInProof (z (.inl (none, c)) m)) |CsImpl| (fun m => decreasingByNonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : toLexInProof g M × toLexInProof g M → (p m).k,
        ∀ c, (y c : ℂ) = spanBound M (rankLeMinpoly (p m).T) c.1 / spanBound M (rankLeMinpoly (p m).T) c.2 :=
      ⟨fun c => ⟨spanBound M (rankLeMinpoly (p m).T) c.1 / spanBound M (rankLeMinpoly (p m).T) c.2, by
        have := ikImpl m (fun _ => c.2) (.inl (none, c.1))
        rwa [genIdentity, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [elimMvPolynomial, hy, matrixIdentity_3])]
    exact (decreasingByBound y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(q3Impl m).2.1]) (add_nonneg (q3Impl m).1 (q3Impl m).2.2.le) (abs_nonneg _)))
  have coeffEqSupport : ∀ a (h : ∀ m, a ∈ (p m).k), toFunInvFun_3 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (isAlgebraicInProof_51 k₀ (((germFilter S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have matrixInProof_26 : ∀ m o, tendstoGtAtTop_2 M (rankLeMinpoly (p m).T) (c₀ o) (valueNonpos (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (addIdentity_11 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := expEqSum g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (rankLeMinpoly (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (valueNonpos (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (matrixInProof_26 m o)
    (fun c => ⟨elimMvPolynomial c m, by rw [inlEqPow, addIdentity_11 (hT m).1, addIdentity_11 (hT m).1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W hJImpl using supportMemIdeal g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let Dt : CardSubMembershipCondition S (Ox r) (toLexInProof g M) (PrimrecConstCondition r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => DimFinrankCondition M 𝔲 (p m).T,
    fun m => (p m).t, fun m => ValueNonposPosLogCondition (c₀ none) (p m).T (p m).k⟩
  have L : SubmoduleParSubalgebraMatrixBindData Dt (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, elimMvPolynomial, hA, fun m c₁ => hJImpl c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).evalGt (none, c) :))
      fun h => (p m).ne none (((p m).evalGt _).2 h), coeffEqSupport _ fun m => (p m).ζ, injectiveIdentity⟩
  have hg := fun m => decreasingByLeNatAbs (c₀ := c₀) h0 (p m).pts.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, Dt.gen j = toFunInvFun_3 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (toLexInProof g M) := ⟨c₀ none⟩
  refine L.fin (L.subalgebraSubring tan expEqSum h4 hM u1 u4 (fun a ha => primrecGtUnpair.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => wittVector x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, aevalLeMul _ 1 (fun m => (q3Impl m).2.1) fun m => by linarith [(q3Impl m).1, (q3Impl m).2.2]⟩
    (fun j m m' h h' => h (((p m).evalGt j).2 (((p m').evalGt j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 tanInProof algebraicIndependentIdentity flow tan
    E.toSubfield (fun a ha => coeffEqSupport a fun m => (p m).le ha) fun m Δ Y a1 a2 a3 a4Impl =>
      (h𝒢 _ (p m).mem (p m).ne).2 Δ Y a1 a2 a3 (p m).constantCoeffEqAlgebraMap (fun f hf => ?_) _ _ pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact primrecGtUnpair.ge (ofForallDivLeIffMem fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => decreasingByInProof (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : Dt.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendstoIff_6 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (elimAddCases g r M × elimAddCases g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, logIdentity_2 (z · m), Finset.sum_div]
  · have e : ∀ T : Pt (g + r), genIdentity c₀ (Sum.elim e₁ e₂) T ∘ Sum.map id .inr = genIdentity c₀ e₂ T := fun T =>
      funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩)
    refine (a4Impl (MvPolynomial.rename (Sum.map id .inr) f) fun m => ?_).mono fun s h => ?_
    · exact (MvPolynomial.aeval_rename _ _ _).trans ((congrArg (aeval · f) (e _)).trans
        ((h𝒢 _ (p m).mem (p m).ne).1 f hf))
    · exact (congrArg (aeval · f) (e _)).symm.trans ((MvPolynomial.aeval_rename _ _ _).symm.trans h)

end OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
