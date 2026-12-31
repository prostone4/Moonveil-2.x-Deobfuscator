// leakd.fr - by prostone

pub fn dedup_leakd_labels(code: &str) -> String {
    if !code.contains("goto leakd_lp") {
        return code.to_string();
    }
    let mut seen: std::collections::HashSet<String> = std::collections::HashSet::new();
    let mut rename: std::collections::HashMap<String, String> = std::collections::HashMap::new();
    let mut out = String::with_capacity(code.len() + 64);
    let trailing_newline = code.ends_with('\n');
    for line in code.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with("::leakd_lp") && trimmed.trim_end().ends_with("::") {
            let name = trimmed
                .trim_end()
                .trim_start_matches(':')
                .trim_end_matches(':')
                .to_string();
            if seen.contains(&name) {
                let new_name = format!("{}_r{}", name, seen.len());
                rename.insert(name.clone(), new_name.clone());
                seen.insert(new_name.clone());
                let indent = &line[..line.len() - trimmed.len()];
                out.push_str(indent);
                out.push_str("::");
                out.push_str(&new_name);
                out.push_str("::\n");
                continue;
            }
            seen.insert(name);
            out.push_str(line);
            out.push('\n');
            continue;
        }
        let mut l = line.to_string();
        if l.contains("goto leakd_lp") {
            for (old, new) in &rename {
                let pat = format!("goto {}", old);
                if l.contains(&pat) {
                    l = l.replace(&pat, &format!("goto {}", new));
                }
            }
        }
        out.push_str(&l);
        out.push('\n');
    }
    if !trailing_newline && out.ends_with('\n') {
        out.pop();
    }
    out
}

// prostone - leakd.fr
