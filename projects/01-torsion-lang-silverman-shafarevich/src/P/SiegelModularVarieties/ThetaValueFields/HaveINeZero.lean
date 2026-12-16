import P.SiegelThetaBounds.ThetaCharacteristics.ValuationBound
import P.SiegelThetaBounds.ThetaCharacteristics.CoeffEqSupport

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13)

theorem arithmeticActionIdentity (hL : TendstoFilterCondition) {g : ℕ} (γ δ : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (γ * δ).1 τ = arithmeticActionImpl γ.1 (arithmeticActionImpl δ.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  have e : derivationInProof (γ * δ).1 = derivationInProof γ.1 * derivationInProof δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h1, h1, h1, e]
  exact ((h4 _ (h2 δ).1).2 τ hτ).2.2 _ (h2 γ).1

theorem coreCondition_40 {g N : ℕ} {γ δ : submoduleAddSubmonoid g}
    (h : γ.1.map (Int.cast : ℤ → ZMod N) = δ.1.map (Int.cast : ℤ → ZMod N)) : CoreCondition N (γ * δ⁻¹).1 1 := by
  have e1 : δ.1 * δ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel δ)
  have e2 : (γ * δ⁻¹).1 - 1 = (γ.1 - δ.1) * δ⁻¹.1 := by rw [sub_mul, e1]; rfl
  intro i j
  rw [e2, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun (congrFun h i) k).symm

theorem ballMembership_4 {n : ℕ} {w finsuppStrictBound : Fin (n + 1) → ℂ} {r : ℝ} (hr : 0 < r) (h : w ∈ ball finsuppStrictBound r) :
    padicIntDistinct w ∈ ball (padicIntDistinct finsuppStrictBound) r :=
  (dist_pi_lt_iff hr).2 fun _ => (dist_pi_lt_iff hr).1 h _

theorem haveINeZero (extInProof_30 : IdealMvPolynomialCondition_4) (hP1 : F.colIdentityMemValuationSubring) (hJImpl : SequenceOfBlowupsCondition.IdealCondition) (hA : AnalyticOnNhdSymCondition) (clsInProof_12 : SubringCoreConditionCondition) (hL : TendstoFilterCondition) : AddSubgroupRowCondition := by
  intro g M m n basisInProof_18 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l G hT hξ hU evalEqFderiv hl ok hspImpl s hs
  classical
  have hM : 0 < M := let ⟨_, ⟨_, ⟨h, _⟩, _⟩, _⟩ := basisInProof_18; h
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × LtImpl g → L := Sum.elim ξ fun k => cond k.1 (G.U' k.2) (G.U k.2)
  let f : ZModTailDistSigData (g + g) (Fin m) → Fin m ⊕ Bool × LtImpl g → ℂ := fun q =>
    Sum.elim q.2 fun k => detNeAlgebraMap l c₀ (sym (symSubmatrix k.1 q.1)) k.2
  have hx : ∀ k, x k ∈ subringInProof_12 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a).1, (hU a).2]
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (symSubmatrix b p.2.1) ∈ pNeEval g ∧ spanBound M (sym (symSubmatrix b p.2.1)) c₀ ≠ 0 := by
    intro b p hp
    obtain ⟨a1, a2, a3, a4Impl, -⟩ := (evalEqFderiv.pts p hp).1
    cases b
    exacts [⟨a1, a3⟩, ⟨a2, a4Impl⟩]
  have heq : ∀ (b : Bool) (γ : Γ), ∀ p ∈ 𝒮,
      sym (symSubmatrix b (inrIdentity γ.1 p.2).1) = arithmeticActionImpl (ρ b γ).1 (sym (symSubmatrix b p.2.1)) := by
    intro b γ p hp
    cases b
    exacts [(evalEqFderiv.zMod_5 γ p hp).1, (evalEqFderiv.zMod_5 γ p hp).2]
  let cls : Γ → Bool → matrixSymplecticGroup g (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have hAevalIdentity_7 : ∀ γ δ : Γ, cls γ = cls δ → ∀ p ∈ 𝒮, f (inrIdentity γ.1 p.2) = f (inrIdentity δ.1 p.2) := by
    intro γ δ e p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, inrIdentity]
    · have hp' := hτ b _ (evalEqFderiv.evalEqFderiv.intermediateFieldAlgebraicNumbers δ.1 δ.2 p hp)
      obtain ⟨-, _, h1⟩ := clsInProof_12 g M basisInProof_18 c₀ (ρ b (γ * δ⁻¹)) (evalEqFderiv.st b _).1 (evalEqFderiv.st b _).2
      have h2 := ((h1 _ hp'.1 hp'.2).2.2 l hl).2 (by rw [map_mul, map_inv]; exact coreCondition_40 (congrFun e b))
      have h3 : sym (symSubmatrix b (inrIdentity γ.1 p.2).1) = arithmeticActionImpl (ρ b (γ * δ⁻¹)).1 (sym (symSubmatrix b (inrIdentity δ.1 p.2).1)) := by
        rw [heq b γ p hp, heq b δ p hp, ← arithmeticActionIdentity hL _ _ (hτ b p hp).1, ← map_mul, inv_mul_cancel_right]
      show detNeAlgebraMap l c₀ (sym (symSubmatrix b (inrIdentity γ.1 p.2).1)) a = detNeAlgebraMap l c₀ (sym (symSubmatrix b (inrIdentity δ.1 p.2).1)) a
      rw [h3]
      exact congrFun h2 a
  have logHeightLeFinrank : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 J))) =
      eval (padicIntDistinct w) (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)) := fun w => eval_rename _ _ _
  have algebraMapInProof_149 : ∀ w : Option (Fin n) → ℂ, padicIntDistinct (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (finSuccEquivIff.2 fun _ => rfl).symm
  let φ' : subringInProof_12 T →+* ℂ := (G.j.comp (s : L →+* L)).comp (subringInProof_12 T).subtype
  have hvImpl : ∀ a ∈ subringInProof_12 T, val φ' a = G.j (s a) := fun a ha => valInProof φ' ha
  obtain ⟨q, hq, e⟩ := valuationBound_36 extInProof_30 hP1 x hx G.j (rename (finSuccEquiv n).symm (mvPolynomialInProof_16 (mvPolynomialInProof_26 J)))
    {a | ∃ q, (padicIntDistinct a.1, q) ∈ 𝒮 ∧ a.2 = f q}
    (by
      obtain ⟨p, hp⟩ := evalEqFderiv.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f p.2), p.2, by rwa [algebraMapInProof_149], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [logHeightLeFinrank]; exact (evalEqFderiv.evalEqFderiv.mem _ hq).1)
    (fun finsuppStrictBound h0 => by
      rw [logHeightLeFinrank] at h0
      obtain ⟨r, hr, 𝓑, b0Impl, b1Impl, b2Impl⟩ := evalEqFderiv.evalEqFderiv.loc _ h0
      refine ⟨r, hr, Set.image2 (fun c t w => f (inrIdentity (Function.invFun cls c).1 (t (padicIntDistinct w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ b0Impl, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (b1Impl t ht).2 (padicIntDistinct w) (ballMembership_4 hr hw)
        have hm' := fun w hw => evalEqFderiv.evalEqFderiv.intermediateFieldAlgebraicNumbers _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (padicIntDistinct (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (padicIntDistinct w)) w :=
          ((b1Impl t ht).1 _ (ballMembership_4 hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => inrIdentity (Function.invFun cls c).1 (t (padicIntDistinct w))) w :=
          (DifferentiableAt.comp (g := submoduleInProof_13 (Function.invFun cls c).1) (f := fun w => (t (padicIntDistinct w)).1) w
            (((hJImpl _).2.2 _).1 _ (evalEqFderiv.hs _ (hm w hw))).differentiableAt d1.fst).prodMk d1.snd
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d2.snd i
        · exact DifferentiableAt.comp (g := fun q : ZModTailDistSigData (g + g) (Fin m) => detNeAlgebraMap l c₀ (sym (symSubmatrix b q.1)) a) w
            (analyticAtGtSym_4 hA l c₀ b a _ (hτ b _ (hm' w hw)).1 (hτ b _ (hm' w hw)).2).differentiableAt d2
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := b2Impl _ hq (ballMembership_4 hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = inrIdentity γ (t (padicIntDistinct a.1)) from e']
        exact hAevalIdentity_7 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm (padicIntDistinct a.1, t (padicIntDistinct a.1)) ((b1Impl t ht).2 _ (ballMembership_4 hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, primrecGtUnpair, -, u4⟩, hφ⟩ := hspImpl _ hq
      refine ⟨φ, hφ, Prod.ext (funext fun i => ?_) (e.trans (funext ?_))⟩
      · exact (finSuccEquivIff.1 (rfl : padicIntDistinct a.1 = padicIntDistinct a.1) i).trans (finSuccEquivIff.1 u1 i).symm
      · rintro (i | ⟨_ | _, b⟩)
        exacts [primrecGtUnpair i, (u4 b).1.symm, (u4 b).2.symm])
    φ' (fun b hb => by rw [hvImpl b (aMembership_14 hb), hs b hb])
    (by
      have e1 : (eval (padicIntDistinct fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (mvPolynomialInProof_8 T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [padicIntDistinct, mvPolynomialInProof_8, hvImpl _ (aMembershipSubringMembershipMem T i), commutesSubgroupEquivEq]
      rw [logHeightLeFinrank]
      have hJ0Impl : J ≠ 0 := fun hJ0Impl => evalEqFderiv.nd (by rw [hJ0Impl]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) hJ0Impl ?_
      refine injectiveInProof_14 hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * J)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ k))
    rw [ok.root]; exact isAlgebraicMatrix (by omega) k)
  refine ⟨_, hq, congrArg padicIntDistinct (funext fun i => hvImpl _ (aMembershipSubringMembershipMem T i)), fun i => ?_, fun k => ?_, fun a => ⟨?_, ?_⟩⟩
  · exact (congrFun e (.inl i)).symm.trans (hvImpl _ (hξ i))
  · show G.j (s (G.ζ k)) = _
    rw [hs _ (hz k), ok.root]
  · exact (hvImpl _ (hU a).1).symm.trans (congrFun e (.inr (false, a)))
  · exact (hvImpl _ (hU a).2).symm.trans (congrFun e (.inr (true, a)))

end SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
