(** Universe levels. *)

type t = int

let of_int n =
  if n < 0 || n = max_int then failwith "invalid universe level";
  n

let zero = 0

let unknown = max_int

let succ n =
  if n = unknown then unknown
  else if n + 1 = unknown then failwith "universe level too large"
  else n + 1

let max (m : t) n = max m n

let leq (m : t) n = m <= n

let to_string n = if n = unknown then "_" else string_of_int n

let pp fmt n = Format.pp_print_string fmt (to_string n)
