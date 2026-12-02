let () =
  Printexc.record_backtrace true;
  Printf.printf "Welcome to BATT!\n%!";
  let () =
    let incdirs =
      let prefix = Filename.dirname @@ Filename.dirname Sys.executable_name in
      let share = Filename.concat (Filename.concat prefix "share") "batt" in
      List.filter Sys.file_exists ["graytt"; "stdlib"; Filename.concat share "stdlib"]
    in
    Common.include_directories_list := incdirs
  in
  let files = ref [] in
  Arg.parse
    (Arg.align
       [
         "-I", Arg.String (fun s -> Common.include_directories_list := s :: !Common.include_directories_list), " Include directory";
         "--crisp-arrow-target", Arg.Set Common.crisp_arr_target, " Ensure that targets of arrows are crisp";
         "--debug", Arg.Set Common.show_debug, " Show debug messages";
         "--de-bruijn", Arg.Set Common.de_bruijn, " Use de Bruijn indices";
         "--no-colors", Arg.Clear Terminal.enable_colors, " Disable colors";
         "--no-builtins", Arg.Clear Common.builtins, " Disable builtins";
         "--no-cache", Arg.Clear Common.cache, " Do not use nor write cached modules (.batto files)";
         "--unsafe-eta", Arg.Set Common.unsafe_eta, " Also use the eta-rule for functions out of tensors, which is not in the paper";
         "--no-stats", Arg.Clear Common.stats, " Do not display statistics at the end";
       ]
    )
    (fun s -> files := s :: !files) "batt [options] files";
  let files = List.rev !files in
  try
    List.iter
      (fun fname ->
         Printf.printf "\nChecking %s...\n%!" fname;
         let decls = Module.parse_file fname in
         Lang.check_decls_toplevel decls
      ) files;
    Lang.finalize_unify ();
    Lang.check_meta ();
    if !Common.stats then Lang.print_stats ()
  with
  | Failure err ->
    let bt = Printexc.raw_backtrace_to_string @@ Printexc.get_raw_backtrace () in
    Common.error "\nError: %s\n\n%s%!" err bt;
    exit 1
