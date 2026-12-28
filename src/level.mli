(** Universe levels. *)

(* Those should not be confused with de Bruijn levels ([Value.level]). *)

(** A level. *)
type t

(** Level given by an integer. Fails when it is not valid, in particular when it is the one of [unknown] (see test/fail/universe-overflow.batt). *)
val of_int : int -> t

(** The level of [U]. *)
val zero : t

(** The level of a universe which is not known yet. This is the largest one. *)
val unknown : t

(** The level of the universe of given level. Fails when it is too large: it is never [unknown] unless the given level is (see test/fail/universe-succ*.batt). *)
val succ : t -> t

(** Maximum of two levels. *)
val max : t -> t -> t

(** Whether a level is smaller than or equal to another one. *)
val leq : t -> t -> bool

val to_string : t -> string

val pp : Format.formatter -> t -> unit
