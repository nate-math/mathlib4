/-
Copyright (c) 2026 Nate Nichols. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nate Nichols
-/
module

public import Mathlib.RingTheory.MvPolynomial.Capelli
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multidegree reduction via the Capelli identity

For polynomials in variables indexed by `ι × κ` (representing vectors in `R^κ` indexed by `ι`),
we equip `MvPolynomial (ι × κ) R` with the multidegree weight
`MvPolynomial.multiDegWeight : ι × κ → (ι →₀ ℕ)` (`(j, i) ↦ Finsupp.single j 1`),
and prove Weyl's Capelli reduction lemma over any field of characteristic zero.

## Main definitions

* `MvPolynomial.multiDegWeight`: the multidegree weight `(j, i) ↦ Finsupp.single j 1`.

## Main results

* `MvPolynomial.polarization_isWeightedHomogeneous`: `polarization a b` shifts multidegree `d` to
  `d - Finsupp.single b 1 + Finsupp.single a 1`.
* `MvPolynomial.polarization_diag_of_isWeightedHomogeneous`: on a polynomial of multidegree `d`,
  `polarization a a f = (d a : R) • f`.
* `MvPolynomial.polarization_eq_zero_of_apply_eq_zero`: if `d b = 0`, then `polarization a b f = 0`.
* `MvPolynomial.capelli_reduction`: if `Inv, A : Subalgebra K (MvPolynomial (ι × κ) K)` (with
  `CharZero K`) satisfy that `Inv` is closed under multihomogeneous components and polarizations,
  `A` is closed under polarizations, and every multihomogeneous element of `Inv` supported on at
  most `Fintype.card κ` indices lies in `A`, then `Inv ≤ A`.
-/

public section

noncomputable section

namespace MvPolynomial

open scoped BigOperators

section MultiHom

variable {R ι κ : Type*} [CommRing R] [Fintype κ]

/-- Multidegree weight assigning `Finsupp.single j 1` to each coordinate `(j, i)` of vector `j`. -/
@[expose] def multiDegWeight (ι κ : Type*) : ι × κ → (ι →₀ ℕ) :=
  fun p ↦ Finsupp.single p.1 1

omit [Fintype κ] in
@[simp]
lemma multiDegWeight_apply (p : ι × κ) :
    multiDegWeight ι κ p = Finsupp.single p.1 1 :=
  rfl

private lemma weight_multiDegWeight_apply (e : ι × κ →₀ ℕ) (a : ι) :
    Finsupp.weight (multiDegWeight ι κ) e a = ∑ i : κ, e (a, i) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum]
  change (FunLike.evalAddMonoidHom (ι →₀ ℕ) a)
    (∑ x ∈ e.support, e x • multiDegWeight ι κ x) = _
  rw [map_sum]
  have hlhs :
      ∑ x ∈ e.support,
        (FunLike.evalAddMonoidHom (ι →₀ ℕ) a) (e x • multiDegWeight ι κ x) =
      ∑ x ∈ e.support.filter (fun x ↦ x.1 = a), e x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [FunLike.evalAddMonoidHom_apply, multiDegWeight_apply, smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : x.1 = a
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  rw [hlhs]
  symm
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_bij (fun i _ ↦ (a, i)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hi).2, rfl⟩
  · intro i₁ _ i₂ _ h; exact congrArg Prod.snd h
  · intro x hx
    obtain ⟨hmem, hfst⟩ := Finset.mem_filter.mp hx
    exact ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : (a, x.2) = x := Prod.ext hfst.symm rfl
      rw [this]; exact Finsupp.mem_support_iff.mp hmem⟩, Prod.ext hfst.symm rfl⟩
  · intro _ _; rfl

/-- Applying `polarization a b` to a multihomogeneous polynomial of multidegree `d` vanishes
whenever `d b = 0`. -/
lemma polarization_eq_zero_of_apply_eq_zero {d : ι →₀ ℕ} {f : MvPolynomial (ι × κ) R}
    (hf : IsWeightedHomogeneous (multiDegWeight ι κ) f d) (a b : ι) (hb : d b = 0) :
    polarization a b f = 0 := by
  classical
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ (by simp) (fun p q _ _ hp hq ↦ by simp [hp, hq])
    (fun r p _ hp ↦ by rw [(polarization a b).map_smul, hp, smul_zero]) hf
  rintro _ ⟨e, he, rfl⟩
  dsimp only
  rw [show AddMonoidAlgebra.single e (1 : R) = monomial e 1 from rfl, polarization_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [pderiv_monomial]
  have hsum : ∑ j : κ, e (b, j) = 0 := by
    rw [← weight_multiDegWeight_apply e b, he, hb]
  have hei : e (b, i) = 0 := by
    have hle := Finset.single_le_sum (f := fun j : κ ↦ e (b, j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  simp [hei]

/-- On a multihomogeneous polynomial of multidegree `d`, `polarization a a` acts as scalar
multiplication by `d a`. -/
lemma polarization_diag_of_isWeightedHomogeneous {d : ι →₀ ℕ} {f : MvPolynomial (ι × κ) R}
    (hf : IsWeightedHomogeneous (multiDegWeight ι κ) f d) (a : ι) :
    polarization a a f = (d a : R) • f := by
  classical
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ (by simp)
    (fun p q _ _ hp hq ↦ by rw [map_add, hp, hq, smul_add])
    (fun r p _ hp ↦ by rw [(polarization a a).map_smul, hp, smul_comm]) hf
  rintro _ ⟨e, he, rfl⟩
  dsimp only
  rw [show AddMonoidAlgebra.single e (1 : R) = monomial e 1 from rfl, polarization_apply]
  have hterm : ∀ i : κ,
      X (a, i) * pderiv (a, i) (monomial e (1 : R)) = (e (a, i) : R) • monomial e 1 :=
    fun i ↦ by
    rw [X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul R]
  simp_rw [hterm, ← Finset.sum_smul, ← Nat.cast_sum, ← weight_multiDegWeight_apply e a,
    show Finsupp.weight (multiDegWeight ι κ) e = d from he]

/-- `polarization a b` maps multihomogeneous polynomials of multidegree `d` to multihomogeneous
polynomials of multidegree `d - Finsupp.single b 1 + Finsupp.single a 1`. -/
lemma polarization_isWeightedHomogeneous {d : ι →₀ ℕ} {f : MvPolynomial (ι × κ) R}
    (hf : IsWeightedHomogeneous (multiDegWeight ι κ) f d) (a b : ι) :
    IsWeightedHomogeneous (multiDegWeight ι κ) (polarization a b f)
      (d - Finsupp.single b 1 + Finsupp.single a 1) := by
  classical
  by_cases hb : d b = 0
  · rw [polarization_eq_zero_of_apply_eq_zero hf a b hb]
    exact isWeightedHomogeneous_zero _ _ _
  · rw [polarization_apply, ← mem_weightedHomogeneousSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mem_weightedHomogeneousSubmodule]
    have hpd : IsWeightedHomogeneous (multiDegWeight ι κ) (pderiv (b, i) f)
        (d - Finsupp.single b 1) := by
      intro e he
      rw [coeff_pderiv] at he
      have hfne : f.coeff (e + Finsupp.single (b, i) 1) ≠ 0 := fun h ↦ he (by simp [h])
      have hdeg := hf hfne
      ext x
      have hx := congrArg (fun m : ι →₀ ℕ ↦ m x) hdeg
      rw [weight_multiDegWeight_apply] at hx ⊢
      simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Prod.mk.injEq] at hx ⊢
      have hsum :
          ∑ j : κ, (e (x, j) + if x = b ∧ j = i then 1 else 0) =
          (∑ j : κ, e (x, j)) + if x = b then 1 else 0 := by
        rw [Finset.sum_add_distrib]
        congr 1
        by_cases hxb : x = b
        · subst hxb; simp
        · simp [hxb]
      rw [hsum] at hx
      by_cases hxb : x = b
      · rw [ite_eq_left hxb] at hx ⊢; omega
      · rw [ite_eq_right hxb] at hx ⊢; omega
    have hX : IsWeightedHomogeneous (multiDegWeight ι κ) (X (a, i) : MvPolynomial (ι × κ) R)
        (Finsupp.single a (1 : ℕ)) := by
      intro e he
      rw [X, coeff_monomial] at he
      by_cases heq : e = Finsupp.single (a, i) 1
      · subst heq
        ext x
        rw [weight_multiDegWeight_apply]
        simp only [Finsupp.single_apply, Prod.mk.injEq]
        by_cases hx : x = a
        · subst hx
          rw [ite_eq_left rfl, Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hn; exact absurd (Finset.mem_univ i) hn
        · rw [ite_eq_right hx]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [hx]
      · rw [ite_eq_right heq] at he; exact absurd rfl he
    have hmul := hX.mul hpd
    rwa [add_comm] at hmul

end MultiHom

section CapelliReduction

variable {R ι κ : Type*} [CommRing R] [Fintype κ]

/-- Column-determinant monomial product parameterized directly by variable tuples. -/
private def colProd [DecidableEq ι] :
    ∀ {t : ℕ}, (Fin t → ι) → (Fin t → ι) → Module.End R (MvPolynomial (ι × κ) R)
  | 0, _, _ => LinearMap.id
  | t + 1, as, bs =>
      ((polarization (as 0) (bs 0)).toLinearMap +
        if as 0 = bs 0 then (t : R) • LinearMap.id else 0).comp
        (colProd (as ∘ Fin.succ) (bs ∘ Fin.succ))

private lemma capelliOp_eq_sum_perm [DecidableEq ι] {s : ℕ} (a b : Fin s → ι) :
    capelliOp (R := R) (κ := κ) a b =
      ∑ σ : Equiv.Perm (Fin s),
        (Equiv.Perm.sign σ : ℤ) • colProd (R := R) (a ∘ σ) b := by
  induction s with
  | zero =>
    apply LinearMap.ext; intro f
    simp [capelliOp_zero, colProd]
  | succ s ih =>
    cases s with
    | zero =>
      apply LinearMap.ext; intro f
      simp [capelliOp_succ, colProd]
    | succ s =>
      rw [capelliOp_succ]
      have hterm : ∀ r : Fin (s + 2),
          ((-1 : R) ^ (r : ℕ)) •
            ((polarization (R := R) (κ := κ) (a r) (b 0)).toLinearMap +
              if a r = b 0 then ((s + 1 : ℕ) : R) • LinearMap.id else 0).comp
              (capelliOp (R := R) (κ := κ) (a ∘ r.succAbove) (b ∘ Fin.succ)) =
          ∑ τ : Equiv.Perm (Fin (s + 1)),
            (Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm r τ) : ℤ) •
              colProd (R := R) (κ := κ) (a ∘ Equiv.Perm.decomposeFin'Symm r τ) b := by
        intro r
        rw [ih (a ∘ r.succAbove) (b ∘ Fin.succ)]
        apply LinearMap.ext; intro f
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          map_sum, map_zsmul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Equiv.Perm.sign_decomposeFin'Symm]
        have h0 : Equiv.Perm.decomposeFin'Symm r τ 0 = r :=
          Equiv.Perm.decomposeFin'Symm_zero r τ
        have hs : (a ∘ Equiv.Perm.decomposeFin'Symm r τ) ∘ Fin.succ =
            (a ∘ r.succAbove) ∘ τ :=
          funext fun p ↦ congrArg a (Equiv.Perm.decomposeFin'Symm_succ r τ p)
        rw [← Int.cast_smul_eq_zsmul R, Algebra.smul_def, Algebra.smul_def]
        simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          map_pow, map_neg, map_one]
        conv_rhs =>
          rw [colProd, LinearMap.comp_apply, LinearMap.add_apply]
          simp only [Function.comp_apply, h0]
        rw [show (a ∘ ⇑(Equiv.Perm.decomposeFin'Symm r τ)) ∘ Fin.succ =
            (a ∘ r.succAbove) ∘ τ from hs]
        rw [LinearMap.add_apply, Algebra.smul_def, map_intCast]
        push_cast
        ring
      simp_rw [hterm]
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv Equiv.Perm.decomposeFin'.symm _ _ fun _ ↦ rfl

private lemma colProd_isWeightedHomogeneous [DecidableEq ι] {t : ℕ} (as bs : Fin t → ι)
    {d : ι →₀ ℕ} {f : MvPolynomial (ι × κ) R}
    (hf : IsWeightedHomogeneous (multiDegWeight ι κ) f d) :
    colProd (R := R) (κ := κ) as bs f = 0 ∨
      ∃ d' : ι →₀ ℕ,
        IsWeightedHomogeneous (multiDegWeight ι κ) (colProd (R := R) (κ := κ) as bs f) d' ∧
        d' + ∑ p : Fin t, Finsupp.single (bs p) 1 =
          d + ∑ p : Fin t, Finsupp.single (as p) 1 := by
  induction t with
  | zero => exact Or.inr ⟨d, hf, by simp⟩
  | succ t ih =>
    rcases ih (as ∘ Fin.succ) (bs ∘ Fin.succ) with hz | ⟨d', hd', hdeg⟩
    · left; simp [colProd, hz]
    · let g := colProd (R := R) (κ := κ) (as ∘ Fin.succ) (bs ∘ Fin.succ) f
      by_cases h0 : d' (bs 0) = 0
      · have hpol0 : polarization (as 0) (bs 0) g = 0 :=
          polarization_eq_zero_of_apply_eq_zero hd' (as 0) (bs 0) h0
        by_cases heq : as 0 = bs 0
        · right
          refine ⟨d', ?_, ?_⟩
          · have hval : colProd (R := R) (κ := κ) as bs f = (t : R) • g := by
              rw [colProd, LinearMap.comp_apply, LinearMap.add_apply, ite_eq_left heq,
                LinearMap.smul_apply, LinearMap.id_apply]
              change polarization (as 0) (bs 0) g + (t : R) • g = (t : R) • g
              rw [hpol0, zero_add]
            rw [hval]
            exact (weightedHomogeneousSubmodule R (multiDegWeight ι κ) d').smul_mem _ hd'
          · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, heq]
            simp only [Function.comp_apply] at hdeg
            rw [← add_assoc, add_right_comm d', hdeg, add_right_comm d, add_assoc]
        · left; simp [colProd, g, hpol0, heq]
      · have hpos : 1 ≤ d' (bs 0) := Nat.pos_of_ne_zero h0
        let d'' : ι →₀ ℕ := d' - Finsupp.single (bs 0) 1 + Finsupp.single (as 0) 1
        right
        refine ⟨d'', ?_, ?_⟩
        · have hp : IsWeightedHomogeneous (multiDegWeight ι κ)
              (polarization (as 0) (bs 0) g) d'' :=
            polarization_isWeightedHomogeneous hd' (as 0) (bs 0)
          have hval : colProd (R := R) (κ := κ) as bs f =
              polarization (as 0) (bs 0) g + if as 0 = bs 0 then (t : R) • g else 0 := by
            by_cases heq : as 0 = bs 0 <;> simp [colProd, g, heq]
          rw [hval]
          by_cases heq : as 0 = bs 0
          · have hd'' : d'' = d' := by
              ext x
              simp only [d'', heq, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases hx : x = bs 0
              · subst hx; rw [ite_eq_left rfl]; omega
              · rw [ite_eq_right hx]; omega
            rw [ite_eq_left heq]
            rw [hd''] at hp ⊢
            exact hp.add ((weightedHomogeneousSubmodule R (multiDegWeight ι κ) d').smul_mem _ hd')
          · rw [ite_eq_right heq, add_zero]; exact hp
        · have hsub : d'' + Finsupp.single (bs 0) 1 = d' + Finsupp.single (as 0) 1 := by
            ext x
            simp only [d'', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hxb : x = bs 0 <;> by_cases hxa : x = as 0
            · rw [ite_eq_left hxb, ite_eq_left hxa]
              have : 1 ≤ d' x := hxb ▸ hpos
              omega
            · rw [ite_eq_left hxb, ite_eq_right hxa]
              have : 1 ≤ d' x := hxb ▸ hpos
              omega
            · rw [ite_eq_right hxb, ite_eq_left hxa]; omega
            · rw [ite_eq_right hxb, ite_eq_right hxa]; omega
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Function.comp_apply] at hdeg
          have hgoal :
              d'' + (Finsupp.single (bs 0) 1 + ∑ p : Fin t, Finsupp.single (bs p.succ) 1) =
              d + (Finsupp.single (as 0) 1 + ∑ p : Fin t, Finsupp.single (as p.succ) 1) := by
            rw [← add_assoc d'', hsub, add_assoc d',
              add_comm (Finsupp.single (as 0) 1), ← add_assoc d', hdeg]
            abel
          exact hgoal

private lemma colProd_diag [DecidableEq ι] {t : ℕ} (a : Fin t → ι) {d : ι →₀ ℕ}
    {f : MvPolynomial (ι × κ) R} (hf : IsWeightedHomogeneous (multiDegWeight ι κ) f d) :
    colProd (R := R) (κ := κ) a a f =
      (∏ p : Fin t, ((d (a p) + (t - 1 - p.val) : ℕ) : R)) • f := by
  induction t with
  | zero => simp [colProd]
  | succ t ih =>
    rw [colProd, LinearMap.comp_apply, ih (a ∘ Fin.succ), map_smul, LinearMap.add_apply,
      ite_eq_left rfl, show (polarization (a 0) (a 0)).toLinearMap f = (d (a 0) : R) • f from
        polarization_diag_of_isWeightedHomogeneous hf (a 0),
      LinearMap.smul_apply, LinearMap.id_apply, Fin.prod_univ_succ, ← add_smul, smul_smul]
    congr 1
    have hshift : ∀ p : Fin t, t + 1 - 1 - p.succ.val = t - 1 - p.val := fun p ↦ by
      simp [Fin.val_succ]; omega
    simp_rw [Function.comp_apply, hshift]
    have h0 : t + 1 - 1 - (0 : Fin (t + 1)).val = t := by simp
    rw [h0]
    push_cast
    ring

private lemma colProd_pull_first [DecidableEq ι] {t : ℕ} (a : Fin t → ι)
    (ha : Function.Injective a) (σ : Equiv.Perm (Fin t)) (hσ : σ ≠ 1)
    (f : MvPolynomial (ι × κ) R) :
    ∃ (j : Fin t) (g : MvPolynomial (ι × κ) R),
      j < σ j ∧
      colProd (R := R) (κ := κ) (a ∘ σ) a f = polarization (a (σ j)) (a j) g ∧
      (∀ (Inv : Subalgebra R (MvPolynomial (ι × κ) R)),
        f ∈ Inv → (∀ h ∈ Inv, ∀ u v : ι, polarization u v h ∈ Inv) → g ∈ Inv) ∧
      (∀ d : ι →₀ ℕ, IsWeightedHomogeneous (multiDegWeight ι κ) f d → g = 0 ∨
        IsWeightedHomogeneous (multiDegWeight ι κ) g
          (d - Finsupp.single (a (σ j)) 1 + Finsupp.single (a j) 1)) := by
  have hmem_col : ∀ {r : ℕ} (as bs : Fin r → ι) (h : MvPolynomial (ι × κ) R)
      (Inv : Subalgebra R (MvPolynomial (ι × κ) R)),
      h ∈ Inv → (∀ u ∈ Inv, ∀ x y : ι, polarization x y u ∈ Inv) →
        colProd (R := R) (κ := κ) as bs h ∈ Inv := by
    intro r
    induction r with
    | zero => intro _ _ h _ hh _; exact hh
    | succ r ihr =>
      intro as bs h Inv hh hpol
      rw [colProd, LinearMap.comp_apply, LinearMap.add_apply]
      have hg := ihr (as ∘ Fin.succ) (bs ∘ Fin.succ) h Inv hh hpol
      by_cases heq : as 0 = bs 0
      · rw [ite_eq_left heq, LinearMap.smul_apply, LinearMap.id_apply]
        exact Inv.add_mem (hpol _ hg _ _) (Inv.smul_mem hg _)
      · rw [ite_eq_right heq, LinearMap.zero_apply, add_zero]
        exact hpol _ hg _ _
  induction t with
  | zero => exact absurd (Subsingleton.elim σ 1) hσ
  | succ t ih =>
    by_cases h0 : σ 0 = 0
    · cases t with
      | zero =>
        exact absurd (Equiv.ext fun x ↦ by fin_cases x; exact h0 : σ = 1) hσ
      | succ t =>
        let τ : Equiv.Perm (Fin (t + 1)) := (Equiv.Perm.decomposeFin' σ).2
        have hσ_eq := Equiv.Perm.decomposeFin'.symm_apply_apply σ
        have hfst : (Equiv.Perm.decomposeFin' σ).1 = 0 := by
          have h := congrArg (fun ρ : Equiv.Perm (Fin (t + 2)) ↦ ρ 0) hσ_eq
          change Equiv.Perm.decomposeFin'Symm (Equiv.Perm.decomposeFin' σ).1
            (Equiv.Perm.decomposeFin' σ).2 0 = σ 0 at h
          rw [Equiv.Perm.decomposeFin'Symm_zero] at h
          exact h.trans h0
        have hτ_eq : ∀ p : Fin (t + 1), σ p.succ = (τ p).succ := fun p ↦ by
          have := congrArg (fun ρ : Equiv.Perm (Fin (t + 2)) ↦ ρ p.succ) hσ_eq
          rw [Equiv.Perm.decomposeFin'_symm, hfst, Equiv.Perm.decomposeFin'Symm_succ] at this
          simpa [τ] using this.symm
        have hτ_ne : τ ≠ 1 := fun h1 ↦ hσ (by
          ext x
          cases x using Fin.cases with
          | zero => rw [h0]; rfl
          | succ p => simp [hτ_eq p, h1])
        obtain ⟨j', g', hj', hcol', hgInv', hghom'⟩ :=
          ih (a ∘ Fin.succ) (ha.comp (Fin.succ_injective _)) τ hτ_ne
        have hcomp_eq : (a ∘ σ) ∘ Fin.succ = (a ∘ Fin.succ) ∘ τ :=
          funext fun p ↦ by simp [hτ_eq p]
        let D0 : Module.End R (MvPolynomial (ι × κ) R) :=
          (polarization (a 0) (a 0)).toLinearMap + ((t + 1 : ℕ) : R) • LinearMap.id
        have hcol_succ : colProd (R := R) (κ := κ) (a ∘ σ) a f =
            D0 (polarization (a (τ j').succ) (a j'.succ) g') := by
          rw [colProd, LinearMap.comp_apply, Function.comp_apply, h0, ite_eq_left rfl,
            hcomp_eq, hcol']
          rfl
        have hne1 : (0 : Fin (t + 2)) ≠ (τ j').succ := (Fin.succ_ne_zero _).symm
        have hne2 : (0 : Fin (t + 2)) ≠ j'.succ := (Fin.succ_ne_zero _).symm
        have hpull : D0 (polarization (a (τ j').succ) (a j'.succ) g') =
            polarization (a (τ j').succ) (a j'.succ) (D0 g') := by
          simp only [D0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add]
          rw [(polarization (a (τ j').succ) (a j'.succ)).map_smul]
          congr 1
          exact polarization_comm_diag (fun h ↦ hne1 (ha h)) (fun h ↦ hne2 (ha h)) g'
        refine ⟨j'.succ, D0 g', ?_, ?_, ?_, ?_⟩
        · rw [hτ_eq j']; exact Fin.succ_lt_succ_iff.mpr hj'
        · rw [hcol_succ, hpull, hτ_eq j']
        · intro Inv hf hpol
          have hg' := hgInv' Inv hf hpol
          simp only [D0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
          exact Inv.add_mem (hpol _ hg' _ _) (Inv.smul_mem hg' _)
        · intro d hfd
          rcases hghom' d hfd with hz | hd'
          · exact Or.inl (by simp [D0, hz])
          · right
            simp only [D0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
            have hdiag : (polarization (a 0) (a 0)).toLinearMap g' =
                (((d - Finsupp.single (a (τ j').succ) (1 : ℕ) +
                    Finsupp.single (a j'.succ) (1 : ℕ)) : ι →₀ ℕ) (a 0) : R) • g' :=
              polarization_diag_of_isWeightedHomogeneous hd' (a 0)
            rw [hdiag, ← add_smul, hτ_eq j']
            exact (weightedHomogeneousSubmodule R (multiDegWeight ι κ) _).smul_mem _ hd'
    · have hpos : (0 : Fin (t + 1)) < σ 0 := Fin.pos_of_ne_zero h0
      let g := colProd (R := R) (κ := κ) ((a ∘ σ) ∘ Fin.succ) (a ∘ Fin.succ) f
      refine ⟨0, g, hpos, ?_, ?_, ?_⟩
      · have hne : a (σ 0) ≠ a 0 := fun h ↦ h0 (ha h)
        simp [colProd, g, hne]
      · intro Inv hf hpol
        exact hmem_col _ _ f Inv hf hpol
      · intro d hfd
        rcases colProd_isWeightedHomogeneous ((a ∘ σ) ∘ Fin.succ) (a ∘ Fin.succ) hfd with
          hz | ⟨d', hd', hdeg⟩
        · exact Or.inl hz
        · right
          have hσ_eq :
              (∑ p : Fin t, Finsupp.single (a (σ p.succ)) (1 : ℕ)) +
                Finsupp.single (a (σ 0)) 1 =
              (∑ p : Fin t, Finsupp.single (a p.succ) (1 : ℕ)) + Finsupp.single (a 0) 1 := by
            have h1 := Fin.sum_univ_succ
              (f := fun p : Fin (t + 1) ↦ Finsupp.single (a (σ p)) (1 : ℕ))
            have h2 := Fin.sum_univ_succ
              (f := fun p : Fin (t + 1) ↦ Finsupp.single (a p) (1 : ℕ))
            have h3 : ∑ p : Fin (t + 1), Finsupp.single (a (σ p)) (1 : ℕ) =
                ∑ p : Fin (t + 1), Finsupp.single (a p) (1 : ℕ) :=
              Fintype.sum_equiv σ _ _ fun _ ↦ rfl
            rw [h1, h2] at h3
            rw [add_comm _ (Finsupp.single (a (σ 0)) 1), add_comm _ (Finsupp.single (a 0) 1)]
            exact h3
          have hd_eq : d' = d - Finsupp.single (a (σ 0)) 1 + Finsupp.single (a 0) 1 := by
            ext x
            have hx1 := congrArg (fun m : ι →₀ ℕ ↦ m x) hdeg
            have hx2 := congrArg (fun m : ι →₀ ℕ ↦ m x) hσ_eq
            have hne : a (σ 0) ≠ a 0 := fun h ↦ h0 (ha h)
            simp only [Function.comp_apply, add_apply, Finsupp.tsub_apply,
              Finsupp.single_apply] at hx1 hx2 ⊢
            by_cases h1 : x = a (σ 0) <;> by_cases h2 : x = a 0
            · exact absurd (h1.symm.trans h2) hne
            · rw [ite_eq_left h1, ite_eq_right h2] at hx2 ⊢; omega
            · rw [ite_eq_right h1, ite_eq_left h2] at hx2 ⊢; omega
            · rw [ite_eq_right h1, ite_eq_right h2] at hx2 ⊢; omega
          exact hd_eq ▸ hd'

/-- Reverse-lexicographic weight of a multidegree supported in `S₀`: transferring one unit from
a larger index `a` to a smaller index `b` decreases the weight by `2 ^ ia - 2 ^ ib > 0`. -/
private def revLexWeight [LinearOrder ι] (S₀ : Finset ι) (d : ι →₀ ℕ) : ℕ :=
  ∑ p : Fin S₀.card, d (S₀.orderEmbOfFin rfl p) * 2 ^ p.val

private lemma revLexWeight_lt [LinearOrder ι] {S₀ : Finset ι} {d : ι →₀ ℕ} {b a : ι}
    (hbS : b ∈ S₀) (haS : a ∈ S₀) (hba : b < a) (ha : 1 ≤ d a) :
    revLexWeight S₀ (d - Finsupp.single a 1 + Finsupp.single b 1) < revLexWeight S₀ d := by
  let e : Fin S₀.card ↪o ι := S₀.orderEmbOfFin rfl
  obtain ⟨ib, hib⟩ : ∃ ib : Fin S₀.card, e ib = b := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hbS
  obtain ⟨ia, hia⟩ : ∃ ia : Fin S₀.card, e ia = a := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact haS
  have hlt_idx : ib < ia := e.lt_iff_lt.mp (by rwa [hib, hia])
  let d' : ι →₀ ℕ := d - Finsupp.single a 1 + Finsupp.single b 1
  have h1 : revLexWeight S₀ d' + 2 ^ ia.val = revLexWeight S₀ d + 2 ^ ib.val := by
    unfold revLexWeight
    have hmerge : ∀ p : Fin S₀.card,
        (d (e p) - if a = e p then 1 else 0) * 2 ^ p.val +
          (if p = ia then 2 ^ ia.val else 0) =
        d (e p) * 2 ^ p.val := by
      intro p
      by_cases hp : p = ia
      · subst hp
        simp only [hia, ↓reduceIte]
        have := Nat.sub_add_cancel ha
        calc (d a - 1) * 2 ^ p.val + 2 ^ p.val
            = ((d a - 1) + 1) * 2 ^ p.val := by ring
          _ = d a * 2 ^ p.val := by rw [this]
      · have hne : a ≠ e p := fun h ↦ hp (e.injective (h.symm.trans hia.symm))
        simp [hp, hne]
    have hL :
        ∑ p : Fin S₀.card, d' (e p) * 2 ^ p.val =
        (∑ p : Fin S₀.card, (d (e p) - if a = e p then 1 else 0) * 2 ^ p.val) + 2 ^ ib.val := by
      have heq : ∀ p : Fin S₀.card,
          d' (e p) * 2 ^ p.val =
          (d (e p) - if a = e p then 1 else 0) * 2 ^ p.val +
            if p = ib then 2 ^ ib.val else 0 := fun p ↦ by
        simp only [d', add_apply, Finsupp.tsub_apply, Finsupp.single_apply, add_mul]
        congr 1
        · by_cases h : e p = a
          · simp [h]
          · simp [h, Ne.symm h]
        · by_cases hp : p = ib
          · subst hp; simp [hib]
          · have hne : e p ≠ b := fun h ↦ hp (e.injective (h.trans hib.symm))
            simp [hp, hne]
      simp_rw [heq, Finset.sum_add_distrib]
      congr 1; simp
    have hR :
        (∑ p : Fin S₀.card, (d (e p) - if a = e p then 1 else 0) * 2 ^ p.val) + 2 ^ ia.val =
        ∑ p : Fin S₀.card, d (e p) * 2 ^ p.val := by
      rw [show 2 ^ ia.val =
            ∑ p : Fin S₀.card, if p = ia then 2 ^ ia.val else 0 by simp,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ hmerge p
    change ∑ p : Fin S₀.card, d' (e p) * 2 ^ p.val + 2 ^ ia.val =
      ∑ p : Fin S₀.card, d (e p) * 2 ^ p.val + 2 ^ ib.val
    rw [hL, ← hR]; ring
  have hlt : 2 ^ ib.val < 2 ^ ia.val := Nat.pow_lt_pow_right (by omega) hlt_idx
  change revLexWeight S₀ d' < revLexWeight S₀ d
  omega

/-- **Weyl's Capelli reduction lemma** over a field of characteristic zero: if `Inv` is closed
under multihomogeneous components and polarizations, `A` is closed under polarizations, and every
multihomogeneous element of `Inv` supported on at most `Fintype.card κ` vector indices lies in `A`,
then `Inv ≤ A`. -/
theorem capelli_reduction {K : Type*} [Field K] [CharZero K] [LinearOrder ι]
    (Inv A : Subalgebra K (MvPolynomial (ι × κ) K))
    (hInv_hom : ∀ f ∈ Inv, ∀ d : ι →₀ ℕ,
      weightedHomogeneousComponent (multiDegWeight ι κ) d f ∈ Inv)
    (hInv_pol : ∀ f ∈ Inv, ∀ a b : ι, polarization a b f ∈ Inv)
    (hA_pol : ∀ f ∈ A, ∀ a b : ι, polarization a b f ∈ A)
    (hA_le : ∀ f ∈ Inv, ∀ d : ι →₀ ℕ,
      IsWeightedHomogeneous (multiDegWeight ι κ) f d →
      d.support.card ≤ Fintype.card κ → f ∈ A) :
    Inv ≤ A := by
  have hhom : ∀ (S₀ : Finset ι) (w : ℕ) (d : ι →₀ ℕ) (f : MvPolynomial (ι × κ) K),
      d.support ⊆ S₀ → revLexWeight S₀ d = w →
      f ∈ Inv → IsWeightedHomogeneous (multiDegWeight ι κ) f d → f ∈ A := by
    intro S₀ w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro d f hdS hw hf hfd
      by_cases hcard : d.support.card ≤ Fintype.card κ
      · exact hA_le f hf d hfd hcard
      · have hge : Fintype.card κ + 1 ≤ d.support.card := by omega
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
        let a : Fin (Fintype.card κ + 1) → ι := fun p ↦ T.orderEmbOfFin hTcard p
        have ha_mono : StrictMono a := (T.orderEmbOfFin hTcard).strictMono
        have ha_inj : Function.Injective a := ha_mono.injective
        have ha_mem : ∀ p, a p ∈ d.support := fun p ↦
          hTsub (Finset.orderEmbOfFin_mem T hTcard p)
        have ha_pos : ∀ p, 0 < d (a p) := fun p ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (ha_mem p))
        have hzero : capelliOp (R := K) (κ := κ) a a f = 0 := by
          rw [capelliOp_eq_zero_of_card_lt (Nat.lt_succ_self (Fintype.card κ)) a ha_inj a]
          simp
        rw [capelliOp_eq_sum_perm a a] at hzero
        simp only [LinearMap.sum_apply, LinearMap.smul_apply] at hzero
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_univ (1 : Equiv.Perm (Fin (Fintype.card κ + 1))))] at hzero
        have h1 :
            (Equiv.Perm.sign (1 : Equiv.Perm (Fin (Fintype.card κ + 1))) : ℤ) •
              colProd (R := K) (κ := κ)
                (a ∘ (1 : Equiv.Perm (Fin (Fintype.card κ + 1)))) a f =
            (∏ p : Fin (Fintype.card κ + 1),
              ((d (a p) + (Fintype.card κ - p.val) : ℕ) : K)) • f := by
          rw [map_one]
          change (1 : ℤ) • colProd (R := K) (κ := κ) a a f = _
          rw [one_smul, colProd_diag a hfd]
          rfl
        rw [h1] at hzero
        have hrest_mem :
            ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (Fintype.card κ + 1))),
              (Equiv.Perm.sign σ : ℤ) • colProd (R := K) (κ := κ) (a ∘ σ) a f ∈ A := by
          refine Subalgebra.sum_mem A fun σ hσ ↦ ?_
          have hσne : σ ≠ 1 := Finset.ne_of_mem_erase hσ
          obtain ⟨j, g, hjlt, hcol, hgInv, hghom⟩ := colProd_pull_first a ha_inj σ hσne f
          rw [hcol]
          have hgA : g ∈ A := by
            rcases hghom d hfd with hz | hgd
            · rw [hz]; exact A.zero_mem
            · let d' : ι →₀ ℕ := d - Finsupp.single (a (σ j)) 1 + Finsupp.single (a j) 1
              have hd'_sub : d'.support ⊆ S₀ := by
                intro x hx
                apply hdS
                rw [Finsupp.mem_support_iff] at hx ⊢
                by_cases hxa : x = a j
                · subst hxa; exact ne_of_gt (ha_pos j)
                · simp only [d', add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hx
                  exact fun hd0 ↦ hx (by simp [hd0, hxa])
              have hw_lt : revLexWeight S₀ d' < w :=
                hw ▸ revLexWeight_lt (hdS (ha_mem j)) (hdS (ha_mem (σ j)))
                  (ha_mono hjlt) (ha_pos (σ j))
              exact ih (revLexWeight S₀ d') hw_lt d' g hd'_sub rfl (hgInv Inv hf hInv_pol) hgd
          have hpol_mem := hA_pol g hgA (a (σ j)) (a j)
          rw [← Int.cast_smul_eq_zsmul K]
          exact A.smul_mem hpol_mem _
        let c : K := ∏ p : Fin (Fintype.card κ + 1),
          ((d (a p) + (Fintype.card κ - p.val) : ℕ) : K)
        have hc_ne : c ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p _ ↦
            Nat.cast_ne_zero.mpr (by have := ha_pos p; omega)
        have hcf_mem : c • f ∈ A := by
          have : c • f =
              -(∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin (Fintype.card κ + 1))),
                (Equiv.Perm.sign σ : ℤ) • colProd (R := K) (κ := κ) (a ∘ σ) a f) :=
            eq_neg_of_add_eq_zero_left hzero
          rw [this]; exact A.neg_mem hrest_mem
        simpa [inv_smul_smul₀ hc_ne] using A.smul_mem hcf_mem c⁻¹
  intro f hf
  rw [← sum_weightedHomogeneousComponent (multiDegWeight ι κ) f,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  refine Subalgebra.sum_mem A fun d _ ↦ ?_
  exact hhom d.support (revLexWeight d.support d) d
    (weightedHomogeneousComponent (multiDegWeight ι κ) d f)
    (Finset.Subset.refl _) rfl (hInv_hom f hf d)
    (weightedHomogeneousComponent_isWeightedHomogeneous d f)

end CapelliReduction

end MvPolynomial
