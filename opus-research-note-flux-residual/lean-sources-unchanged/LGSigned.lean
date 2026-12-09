import Mathlib

/-!
# LGSigned — a generic signed-contribution calculus ("flux" and "residual")

Independent of Schubert varieties.  A finite family `ι` of signed (`σ x = ±1`) contributions with
weights `w x : Λ`.  *Flux* `F` = total unsigned activity (`= |ι|`), *residual* `R = Σ σ x e^{w x}`
in the group algebra `ℤ[Λ]`.

Proved: `R = 0` ⟺ positive and negative multiplicities agree at every weight ⟺ there is a
weight-preserving bijection between the positive and the negative contributions ⟺ there is a
weight-preserving sign-reversing involution (necessarily fixed-point free).  Nothing here says
anything about whether any particular family has residual 0.
-/
namespace DM3LG
open AddMonoidAlgebra

section
variable (Λ : Type*) [AddCommGroup Λ] (ι : Type*) [Fintype ι]

/-- finite signed contributions with weights -/
structure SignedContribs where
  σ : ι → ℤ
  hσ : ∀ x, σ x = 1 ∨ σ x = -1
  w : ι → Λ

end

variable {Λ : Type*} [AddCommGroup Λ] {ι : Type*} [Fintype ι]

/-- total unsigned activity (flux) -/
def SignedContribs.flux (C : SignedContribs Λ ι) : ℕ := ∑ x, (C.σ x).natAbs

/-- algebraic residual in `ℤ[Λ]` -/
noncomputable def SignedContribs.residual (C : SignedContribs Λ ι) : AddMonoidAlgebra ℤ Λ :=
  ∑ x, single (C.w x) (C.σ x)

theorem SignedContribs.flux_eq_card (C : SignedContribs Λ ι) : C.flux = Fintype.card ι := by
  unfold flux
  rw [Fintype.card, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ => ?_
  rcases C.hσ x with h | h <;> simp [h]

open Classical in
/-- net multiplicity at a weight -/
noncomputable def SignedContribs.net (C : SignedContribs Λ ι) (l : Λ) : ℤ :=
  ∑ x ∈ Finset.univ.filter (fun x => C.w x = l), C.σ x

open Classical in
theorem SignedContribs.coeff_residual (C : SignedContribs Λ ι) (l : Λ) :
    (C.residual).coeff l = C.net l := by
  unfold residual net
  rw [coeff_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_single, Finsupp.single_apply]

open Classical in
theorem SignedContribs.residual_eq_zero_iff (C : SignedContribs Λ ι) :
    C.residual = 0 ↔ ∀ l, C.net l = 0 := by
  constructor
  · intro h l; rw [← C.coeff_residual, h]; simp [coeff_zero]
  · intro h
    apply AddMonoidAlgebra.ext
    ext l
    rw [C.coeff_residual, h l]; simp [coeff_zero]

open Classical in
/-- number of positive / negative contributions at weight `l` -/
noncomputable def SignedContribs.posCount (C : SignedContribs Λ ι) (l : Λ) : ℕ :=
  (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = 1)).card

open Classical in
noncomputable def SignedContribs.negCount (C : SignedContribs Λ ι) (l : Λ) : ℕ :=
  (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = -1)).card

open Classical in
theorem SignedContribs.net_eq (C : SignedContribs Λ ι) (l : Λ) :
    C.net l = (C.posCount l : ℤ) - (C.negCount l : ℤ) := by
  unfold net posCount negCount
  have h1 : (Finset.univ.filter (fun x => C.w x = l)) =
      (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = 1)) ∪
      (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = -1)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h; rcases C.hσ x with e | e
      · exact Or.inl ⟨h, e⟩
      · exact Or.inr ⟨h, e⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = 1))
      (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = -1)) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_filter] at hx hy; omega
  rw [h1, Finset.sum_union hd]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => by simp only [Finset.mem_filter] at hx; exact hx.2.2),
      Finset.sum_congr (s₂ := Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = -1)) rfl
        (g := fun _ => (-1 : ℤ)) (fun x hx => by simp only [Finset.mem_filter] at hx; exact hx.2.2)]
  simp; ring

open Classical in
/-- **R = 0 iff positive and negative multiplicities agree at every weight.** -/
theorem SignedContribs.residual_eq_zero_iff_counts (C : SignedContribs Λ ι) :
    C.residual = 0 ↔ ∀ l, C.posCount l = C.negCount l := by
  rw [residual_eq_zero_iff]
  refine forall_congr' fun l => ?_
  rw [net_eq]; omega

/-- weight-preserving bijection between positive and negative contributions -/
def SignedContribs.Paired (C : SignedContribs Λ ι) : Prop :=
  ∃ e : {x // C.σ x = 1} ≃ {x // C.σ x = -1}, ∀ x, C.w (e x).1 = C.w x.1

open Classical in
theorem SignedContribs.fibre_card (C : SignedContribs Λ ι) (s : ℤ) (l : Λ) :
    Fintype.card {x : {x // C.σ x = s} // C.w x.1 = l}
      = (Finset.univ.filter (fun x => C.w x = l ∧ C.σ x = s)).card := by
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }

open Classical in
/-- **R = 0 iff there is a weight-preserving bijection between the positive and the negative parts.** -/
theorem SignedContribs.residual_eq_zero_iff_paired (C : SignedContribs Λ ι) :
    C.residual = 0 ↔ C.Paired := by
  rw [residual_eq_zero_iff_counts]
  constructor
  · intro h
    have hfib : ∀ l, Nonempty ({x : {x // C.σ x = 1} // C.w x.1 = l} ≃
        {y : {x // C.σ x = -1} // C.w y.1 = l}) := by
      intro l
      apply Nonempty.intro
      apply Fintype.equivOfCardEq
      rw [C.fibre_card 1 l, C.fibre_card (-1) l]
      exact h l
    have hmap := Equiv.ofFiberEquiv_map (f := fun x : {x // C.σ x = 1} => C.w x.1)
      (g := fun y : {x // C.σ x = -1} => C.w y.1) (fun l => (hfib l).some)
    exact ⟨_, hmap⟩
  · rintro ⟨e, he⟩ l
    have : Nonempty ({x : {x // C.σ x = 1} // C.w x.1 = l} ≃
        {y : {x // C.σ x = -1} // C.w y.1 = l}) :=
      ⟨Equiv.subtypeEquiv e (fun x => by rw [he x])⟩
    have h2 := Fintype.card_congr this.some
    rw [C.fibre_card 1 l, C.fibre_card (-1) l] at h2
    exact h2

/-- sign-reversing, weight-preserving involution -/
def SignedContribs.HasInvolution (C : SignedContribs Λ ι) : Prop :=
  ∃ τ : ι → ι, Function.Involutive τ ∧ (∀ x, C.σ (τ x) = - C.σ x) ∧ (∀ x, C.w (τ x) = C.w x)

/-- **Constructive cancellation**: an explicit sign-reversing weight-preserving involution gives `R = 0`
(and such an involution is automatically fixed-point free). -/
theorem SignedContribs.residual_eq_zero_of_involution (C : SignedContribs Λ ι)
    (h : C.HasInvolution) : C.residual = 0 := by
  classical
  obtain ⟨τ, hτ, hσ, hw⟩ := h
  rw [residual_eq_zero_iff]
  intro l
  unfold net
  have hbij : Function.Bijective τ := hτ.bijective
  let e : ι ≃ ι := Equiv.ofBijective τ hbij
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => C.w x = l), C.σ x
      = ∑ x ∈ Finset.univ.filter (fun x => C.w x = l), C.σ (τ x) := by
    refine Finset.sum_bij (fun x _ => τ x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; rw [hw]; exact hx
    · intro a _ b _ h; exact hbij.1 h
    · intro y hy
      refine ⟨τ y, ?_, hτ y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; rw [hw]; exact hy
    · intro x _; rw [hτ x]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => C.w x = l), C.σ (τ x)
      = - ∑ x ∈ Finset.univ.filter (fun x => C.w x = l), C.σ x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun x _ => hσ x
  omega

/-- converse: a pairing yields an involution -/
theorem SignedContribs.hasInvolution_of_paired (C : SignedContribs Λ ι) (h : C.Paired) :
    C.HasInvolution := by
  classical
  obtain ⟨e, he⟩ := h
  let τ : ι → ι := fun x => if hx : C.σ x = 1 then (e ⟨x, hx⟩).1
      else if hy : C.σ x = -1 then (e.symm ⟨x, hy⟩).1 else x
  have tpos : ∀ x (hx : C.σ x = 1), τ x = (e ⟨x, hx⟩).1 := fun x hx => by
    show (if hx : C.σ x = 1 then (e ⟨x, hx⟩).1
      else if hy : C.σ x = -1 then (e.symm ⟨x, hy⟩).1 else x) = _
    rw [dif_pos hx]
  have tneg : ∀ x (hx : C.σ x = -1), τ x = (e.symm ⟨x, hx⟩).1 := fun x hx => by
    have h2 : ¬ C.σ x = 1 := by omega
    show (if hx : C.σ x = 1 then (e ⟨x, hx⟩).1
      else if hy : C.σ x = -1 then (e.symm ⟨x, hy⟩).1 else x) = _
    rw [dif_neg h2, dif_pos hx]
  have kpos : ∀ p : {x // C.σ x = 1}, τ (e p).1 = p.1 := fun p => by
    rw [tneg _ (e p).2]; simp
  have kneg : ∀ q : {x // C.σ x = -1}, τ (e.symm q).1 = q.1 := fun q => by
    rw [tpos _ (e.symm q).2]; simp
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro x
    rcases C.hσ x with hx | hx
    · rw [tpos x hx]; exact kpos ⟨x, hx⟩
    · rw [tneg x hx]; exact kneg ⟨x, hx⟩
  · intro x
    rcases C.hσ x with hx | hx
    · rw [tpos x hx, hx]; have := (e ⟨x, hx⟩).2; omega
    · rw [tneg x hx, hx]; have := (e.symm ⟨x, hx⟩).2; omega
  · intro x
    rcases C.hσ x with hx | hx
    · rw [tpos x hx]; exact he ⟨x, hx⟩
    · rw [tneg x hx]
      have := he (e.symm ⟨x, hx⟩); simp at this; exact this.symm

end DM3LG

open DM3LG in
#print axioms SignedContribs.residual_eq_zero_iff_paired
open DM3LG in
#print axioms SignedContribs.residual_eq_zero_of_involution
open DM3LG in
#print axioms SignedContribs.hasInvolution_of_paired
